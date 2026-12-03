#!/usr/bin/env python3
"""Build and replay the C2 sequencing battery from the pinned c-testsuite.

The test cases are third-party sources and are deliberately kept outside the
repository.  ``--generate`` records only their names, hashes, parser-derived
focus clause, expected bytes, and the four native oracle observations.  The
same rows can then be replayed with ``--run`` when the external checkout is
available.  Source classification uses Clang's JSON AST through
``harness.c_frontend`` and never parses C source text itself.
"""

from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from c_frontend import ast, source_nodes


ROOT = Path(__file__).resolve().parents[1]
PINNED_REV = "5c7275656d751de0e68b2d340a95b5681858ed07"
CLANG_PROFILE = ["-std=c23", "-D_FORTIFY_SOURCE=0", "-fno-strict-aliasing"]
GCC_PROFILE = ["-std=c2x", "-D_FORTIFY_SOURCE=0", "-fno-strict-aliasing"]


def command_version(executable: str) -> str:
    result = subprocess.run([executable, "--version"], capture_output=True,
                            text=True, check=False)
    return (result.stdout or "").splitlines()[0] if result.stdout else ""


def native_run(compiler: str, source: Path, work: Path, label: str,
               optimize: str, profile: list[str], sanitize: bool = False) -> dict:
    binary = work / label
    flags = profile + [optimize, "-g"]
    if sanitize:
        flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
    compile_result = subprocess.run(
        [compiler, *flags, str(source), "-o", str(binary)],
        capture_output=True, check=False, cwd=work)
    if compile_result.returncode:
        return {
            "status": "compile-failed",
            "exit": compile_result.returncode,
            "stdout": "",
            "stderr": compile_result.stderr.decode("utf-8", "replace"),
        }
    try:
        result = subprocess.run([str(binary)], capture_output=True,
                                timeout=30, check=False, cwd=work)
        return {
            "status": "ran",
            "exit": result.returncode,
            "stdout": base64.b64encode(result.stdout).decode("ascii"),
            "stderr": result.stderr.decode("utf-8", "replace"),
        }
    except subprocess.TimeoutExpired as error:
        return {
            "status": "timeout",
            "exit": None,
            "stdout": base64.b64encode(error.stdout or b"").decode("ascii"),
            "stderr": (error.stderr or b"").decode("utf-8", "replace"),
        }
    finally:
        binary.unlink(missing_ok=True)


def output_tuple(row: dict, compiler: str, optimize: str) -> tuple:
    value = row["oracles"][compiler][optimize]
    return value.get("status"), value.get("exit"), value.get("stdout")


def has_sanitizer_diagnostic(result: dict) -> bool:
    text = result.get("stderr", "")
    return any(marker in text for marker in (
        "runtime error:", "AddressSanitizer", "UndefinedBehaviorSanitizer",
    ))


def focus_for(nodes: list[dict]) -> tuple[str, str]:
    ops = {n.get("opcode") for n in nodes if n.get("kind") in (
        "UnaryOperator", "BinaryOperator", "CompoundAssignOperator")}
    if ops & {"++", "--"}:
        return ("C23 §6.5p2", "side-effect sequencing")
    if any(n.get("kind") == "CallExpr" for n in nodes):
        return ("C23 §6.5.2.2p10", "function-call argument sequencing")
    if ops & {"=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="}:
        return ("C23 §6.5.16.3", "assignment sequencing")
    return ("C23 §6.5", "expression evaluation")


def source_row(source_root: Path, source: Path, work: Path) -> dict | None:
    try:
        tree = ast(str(source))
    except (RuntimeError, ValueError):
        return None
    nodes = list(source_nodes(tree, str(source)))
    relevant = {"UnaryOperator", "BinaryOperator", "CompoundAssignOperator",
                "CallExpr"}
    if not any(n.get("kind") in relevant for n in nodes):
        return None
    clause, focus = focus_for(nodes)
    rel = source.relative_to(source_root).as_posix()
    expected_path = Path(str(source) + ".expected")
    expected = expected_path.read_bytes() if expected_path.exists() else b""
    row = {
        "id": "c-testsuite/" + rel,
        "source": rel,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "clause": clause,
        "focus": focus,
        "expected_stdout": base64.b64encode(expected).decode("ascii"),
        "oracles": {},
    }
    clang = os.environ.get("LEAN_C_CLANG", "clang")
    gcc = os.environ.get("LEAN_C_GCC", "gcc")
    for name, compiler, profile in (("clang", clang, CLANG_PROFILE),
                                    ("gcc", gcc, GCC_PROFILE)):
        row["oracles"][name] = {
            "O0": native_run(compiler, source, work, "native", "-O0", profile),
            "O2": native_run(compiler, source, work, "native", "-O2", profile),
        }
    row["sanitizer"] = native_run(clang, source, work, "native-san", "-O0",
                                   CLANG_PROFILE, True)
    outputs = [output_tuple(row, name, opt)
               for name in ("clang", "gcc") for opt in ("O0", "O2")]
    same_oracle = len(set(outputs)) == 1
    expected_tuple = ("ran", 0, row["expected_stdout"])
    sanitizer_ub = has_sanitizer_diagnostic(row["sanitizer"])
    if not same_oracle or sanitizer_ub or outputs[0] != expected_tuple:
        row["standard"] = "must-refuse"
        reasons = []
        if not same_oracle:
            reasons.append("unspecified or implementation-dependent oracle result")
        if sanitizer_ub:
            reasons.append("sanitizer reports undefined behavior")
        if outputs[0] != expected_tuple:
            reasons.append("suite expected output is not the native C result")
        row["standard_reason"] = "; ".join(reasons)
    else:
        row["standard"] = "defined"
        row["standard_value"] = {
            "exit": 0,
            "stdout": row["expected_stdout"],
        }
    if row["standard"] == "must-refuse":
        row["standard_value"] = {
            "kind": "must-refuse",
            "reason": row["standard_reason"],
        }
    # Oracle output means stdout and termination.  Diagnostics are used above
    # to classify UB and compile failures but are machine-path dependent and
    # do not belong in the committed source-derived manifest.
    for observations in row["oracles"].values():
        for observation in observations.values():
            observation.pop("stderr", None)
    row["sanitizer"].pop("stderr", None)
    return row


def generate(source_root: Path, output: Path, limit: int | None) -> int:
    source_dir = source_root / "single-exec"
    sources = sorted(source_dir.glob("*.c"))
    if limit is not None:
        sources = sources[:limit]
    rows = []
    with tempfile.TemporaryDirectory(prefix="c2-battery-",
                                      dir=os.environ.get("TMPDIR")) as temp:
        work = Path(temp)
        for source in sources:
            row = source_row(source_dir, source, work)
            if row is not None:
                rows.append(row)
    data = {
        "corpus": {
            "slug": "c-testsuite/c-testsuite",
            "revision": PINNED_REV,
            "source_subdir": "tests/single-exec",
            "oracle": "Clang and GCC at O0/O2, sanitizer with pinned Clang",
            "expected_standard": "C23 N3220, with C23 §6.5p2 UB/unspecified cases refused",
            "rows": len(rows),
        },
        "rows": rows,
    }
    output.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    counts = collections.Counter(row["standard"] for row in rows)
    print("generated", len(rows), "rows", dict(sorted(counts.items())))
    return 0


def model_row(row: dict, source_root: Path, work: Path) -> tuple[str, str]:
    source = source_root / row["source"]
    if not source.is_file():
        return "EXTRACT", "source is absent from the pinned external checkout"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != row["source_sha256"]:
        return "EXTRACT", "source hash does not match the pinned battery row"
    envelope = work / (row["id"].replace("/", "__") + ".json")
    extracted = subprocess.run(
        [sys.executable, str(ROOT / "extractors" / "c" / "extract.py"),
         str(source), "-o", str(envelope)],
        capture_output=True, text=True, check=False,
        env={**os.environ, "LEAN_C_CLANG": os.environ.get("LEAN_C_CLANG", "clang")},
    )
    if extracted.returncode:
        return "EXTRACT", extracted.stderr[-800:]
    runner = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
    command = [str(runner)] if runner.exists() else ["lake", "exe", "c-torture-run"]
    try:
        model = subprocess.run(command + ["--single", str(envelope), "512"],
                               capture_output=True, text=True, check=False,
                               cwd=ROOT, timeout=30,
                               env={**os.environ,
                                    "LEAN_C_CLANG": os.environ.get("LEAN_C_CLANG", "clang")})
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "model exceeded the fixed 30-second per-row wall"
    if row["standard"] == "must-refuse":
        if model.returncode == 3:
            return "REFUSE", (model.stderr or "loud refusal").strip()
        return "DIVERGE", "model answered a standard-must-refuse row"
    if model.returncode != 0:
        return "DIVERGE", (model.stderr or model.stdout)[-800:]
    marker = model.stdout.rfind("ok\t")
    if marker < 0 or model.stdout[marker:].splitlines()[0] != "ok\t0":
        return "DIVERGE", "model did not return integer zero"
    expected = base64.b64decode(row["standard_value"]["stdout"])
    if model.stdout[:marker].encode() != expected:
        return "DIVERGE", "model stdout differs from the standard value"
    return "MATCH", "model output equals the expected standard value"


def replay(source_root: Path, manifest: Path, baseline: Path) -> int:
    data = json.loads(manifest.read_text())
    rows = data["rows"]
    counts = collections.Counter()
    details = {}
    with tempfile.TemporaryDirectory(prefix="c2-model-",
                                      dir=os.environ.get("TMPDIR")) as temp:
        work = Path(temp)
        for row in rows:
            verdict, detail = model_row(row, source_root, work)
            counts[verdict] += 1
            details[row["id"]] = {"verdict": verdict, "detail": detail}
            print(row["id"] + ": " + verdict + " " + detail)
    result = {
        "corpus_revision": data["corpus"]["revision"],
        "rows": len(rows),
        "counts": dict(sorted(counts.items())),
        "rows_by_id": details,
    }
    baseline.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("C2 baseline:", dict(sorted(counts.items())))
    return 1 if counts.get("DIVERGE") else 0


def check_manifest(manifest: Path) -> int:
    data = json.loads(manifest.read_text())
    rows = data.get("rows", [])
    if len(rows) < 150:
        raise SystemExit("C2 manifest has fewer than 150 source-derived rows")
    required = {"id", "source", "source_sha256", "clause", "oracles",
                "standard", "standard_value"}
    seen = set()
    for row in rows:
        missing = required - set(row)
        if missing:
            raise SystemExit(row.get("id", "<unknown>") +
                             ": missing " + ", ".join(sorted(missing)))
        if row["id"] in seen:
            raise SystemExit("duplicate row " + row["id"])
        seen.add(row["id"])
        for compiler in ("clang", "gcc"):
            for optimize in ("O0", "O2"):
                observation = row["oracles"].get(compiler, {}).get(optimize)
                if not isinstance(observation, dict) or not {
                        "status", "exit", "stdout"} <= set(observation):
                    raise SystemExit(row["id"] + ": missing " + compiler +
                                     " " + optimize + " oracle output")
        value = row["standard_value"]
        if row["standard"] == "defined":
            if not {"exit", "stdout"} <= set(value):
                raise SystemExit(row["id"] + ": missing defined standard value")
        elif row["standard"] == "must-refuse":
            if value.get("kind") != "must-refuse" or not value.get("reason"):
                raise SystemExit(row["id"] + ": missing must-refuse reason")
        else:
            raise SystemExit(row["id"] + ": unknown standard classification")
    print("C2 manifest check: %d rows, all clauses/oracles/standard values present" %
          len(rows))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", type=Path, required=True,
                        help="external c-testsuite/tests directory")
    parser.add_argument("--output", type=Path,
                        default=ROOT / "harness" / "c2_battery.json")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--check-manifest", action="store_true")
    parser.add_argument("--baseline-output", type=Path,
                        default=ROOT / "harness" / "c2_battery_baseline.json")
    args = parser.parse_args()
    modes = sum(bool(value) for value in
                (args.generate, args.run, args.check_manifest))
    if modes != 1:
        parser.error("choose exactly one of --generate, --run, or --check-manifest")
    if args.generate:
        return generate(args.source_root, args.output, args.limit)
    if args.check_manifest:
        return check_manifest(args.output)
    return replay(args.source_root / "single-exec", args.output,
                  args.baseline_output)


if __name__ == "__main__":
    raise SystemExit(main())
