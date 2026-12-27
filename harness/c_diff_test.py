#!/usr/bin/env python3
"""Pinned Clang/Lean differential rows for the C tier.

Every row compiles the unchanged source with the exact pinned compiler and
profile flags, extracts the same source with that compiler, and runs the
resulting envelope through the C model. Missing or mismatched oracle inputs are
ORACLE, never a green match.  A native assertion/UB result is a refusal or
divergence according to the row, never an unavailable oracle.

The ``--cases`` option also runs source-file manifests.  The C audit battery
uses it with ``--audit-baseline``.  That mode requires every measured row to
match its frozen class or to be one of the recorded reds, and rejects new
reds, stale reds, and omitted rows.
"""

from __future__ import print_function

import argparse
import base64
import importlib.util
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "harness" / "c_cases.json"
_extract_spec = importlib.util.spec_from_file_location(
    "c_extractor_pin", ROOT / "extractors" / "c" / "extract.py")
_extract = importlib.util.module_from_spec(_extract_spec)
_extract_spec.loader.exec_module(_extract)
PINNED_VERSION = _extract.PINNED_FRONTEND_VERSION
PROFILE_FLAGS = ["-std=c23", "-D_FORTIFY_SOURCE=0"]
COMPILE_FLAGS = ["--no-default-config", "-std=c23", "-O0", "-g",
                 "-D_FORTIFY_SOURCE=0", "-fno-strict-aliasing"]
GCC_COMPILE_FLAGS = ["-std=c2x", "-O0", "-g", "-D_FORTIFY_SOURCE=0",
                     "-fno-strict-aliasing"]
LINK_FLAGS = ["-lm"]


def run(args, env=None, timeout=120):
    return subprocess.run(args, cwd=str(ROOT), env=env, text=True,
                          capture_output=True, timeout=timeout)


def oracle():
    requested = os.environ.get("LEAN_C_CLANG", "clang")
    executable = shutil.which(requested) if os.path.basename(requested) == requested else requested
    if not executable or not os.path.exists(executable):
        return None, "set LEAN_C_CLANG to the pinned compiler"
    probed = run([executable, "--version"])
    first = probed.stdout.splitlines()[0] if probed.stdout else ""
    if probed.returncode != 0 or first != PINNED_VERSION:
        return None, "expected %s, got %s" % (PINNED_VERSION, first or "<none>")
    return executable, first


def gcc_oracle():
    executable = shutil.which(os.environ.get("LEAN_C_GCC", "gcc"))
    if not executable:
        return None, "set LEAN_C_GCC to a GCC 11.5–13.3 cross-check compiler"
    probed = run([executable, "--version"])
    first = probed.stdout.splitlines()[0] if probed.stdout else ""
    match = re.search(r"\b([0-9]+)\.([0-9]+)(?:\.[0-9]+)?\b", first)
    if probed.returncode != 0 or not match:
        return None, "expected GCC 11.5–13.3, got " + (first or "<none>")
    major, minor = int(match.group(1)), int(match.group(2))
    supported = (major == 11 and minor >= 5) or major == 12 or (major == 13 and minor <= 3)
    if not supported:
        return None, "expected GCC 11.5–13.3, got " + (first or "<none>")
    return executable, "GCC cross-check range 11.5–13.3: " + first


def model_env(clang, record_layout_plugin=None, structured_type_plugin=None,
              floating_bits_plugin=None):
    env = dict(os.environ)
    env["LEAN_C_CLANG"] = clang
    if record_layout_plugin:
        env["LEAN_C_RECORD_LAYOUT_PLUGIN"] = record_layout_plugin
    if structured_type_plugin:
        env["LEAN_C_STRUCTURED_TYPE_PLUGIN"] = structured_type_plugin
    if floating_bits_plugin:
        env["LEAN_C_FLOATING_BITS_PLUGIN"] = floating_bits_plugin
    return env


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def check_envelope(payload, checks, name):
    nodes = list(walk(payload))
    for check in checks:
        if check == "array_filler":
            if not any(n.get("kind") == "InitListExpr" and
                       "array_filler" in n for n in nodes):
                return name + ": missing required array_filler field"
        elif check == "compound_promotion":
            compounds = [n for n in nodes
                         if n.get("kind") == "CompoundAssignOperator"]
            if not compounds or any(not n.get("compute_lhs_type") or
                                    not n.get("compute_result_type")
                                    for n in compounds):
                return name + ": missing Clang compound promotion evidence"
        elif check == "record_attributes":
            wanted = {"P": "MaxFieldAlignmentAttr", "Q": "PackedAttr",
                      "R": "AlignedAttr"}
            records = {n.get("name"): n for n in nodes
                       if n.get("kind") == "RecordDecl"}
            for record, attr in wanted.items():
                fields = records.get(record, {}).get("fields", [])
                found = {f.get("c_kind") for f in fields
                         if f.get("kind") == "Unsupported"}
                if attr not in found:
                    return name + ": attribute was dropped: " + record
        elif check == "record_layout":
            if not any(n.get("kind") == "RecordDecl" and
                       isinstance(n.get("record_layout"), dict)
                       for n in nodes):
                return name + ": missing parser-native record layout"
        elif check == "type_layout":
            if not payload.get("type_layouts"):
                return name + ": missing parser-native type layout"
        elif check == "type_layout_sizes":
            layouts = payload.get("type_layouts")
            if not isinstance(layouts, list) or not any(
                    row.get("element_size_bytes") == 4 for row in layouts):
                return name + ": missing parser-native array element size"
            if not any(row.get("pointee_size_bytes") == 4 for row in layouts):
                return name + ": missing parser-native pointer pointee size"
        elif check == "type_layout_element_size":
            layouts = payload.get("type_layouts")
            if not isinstance(layouts, list) or not any(
                    isinstance(row.get("element_size_bytes"), int) and
                    row.get("element_size_bytes") > 0 for row in layouts):
                return name + ": missing parser-native array element size"
        elif check == "structured_types":
            rows = payload.get("structured_types")
            if not isinstance(rows, list) or not rows:
                return name + ": missing parser-native structured types"
            if any(not isinstance(row, dict) or
                   not isinstance(row.get("decl_id"), str) or
                   not isinstance(row.get("type"), dict) for row in rows):
                return name + ": malformed parser-native structured type"
        elif check == "floating_bits":
            if not any(n.get("kind") == "FloatingLiteral" and
                       isinstance(n.get("float_bits_hex"), str) and
                       isinstance(n.get("float_bit_width"), int)
                       for n in nodes):
                return name + ": missing parser-native floating bits"
        else:
            return name + ": unknown envelope check " + check
    return None


def selected(row, key, record_layout_plugin, structured_type_plugin=None,
             floating_bits_plugin=None):
    """Use the expectation for the parser observations supplied to the run."""
    if structured_type_plugin and "structured_" + key in row:
        return row["structured_" + key]
    if floating_bits_plugin and "floating_" + key in row:
        return row["floating_" + key]
    if record_layout_plugin:
        return row.get("layout_" + key, row.get(key))
    return row.get(key)


def _classify_extraction_failure(expected_kind, expected_error, detail,
                                 parser_refusal=False):
    """Classify a failed extraction without turning setup errors into refusals."""
    if expected_kind == "extract":
        if expected_error and expected_error not in detail:
            return "DIVERGE", "expected extraction refusal %r, got %r" % (
                expected_error, detail)
        return "REFUSE", detail
    if parser_refusal and expected_error:
        if expected_error not in detail:
            return "DIVERGE", "expected parser refusal %r, got %r" % (
                expected_error, detail)
        return "REFUSE", detail
    # Rows expecting a model refusal need a valid envelope before the model can
    # produce that refusal.  Missing plugins, probe crashes and parser setup
    # failures are extraction outcomes, never semantic refusals.
    return "EXTRACT", detail


def _classify(row, clang, gcc, work, record_layout_plugin=None, structured_type_plugin=None,
             floating_bits_plugin=None):
    expected_kind = selected(row, "expect", record_layout_plugin,
                             structured_type_plugin, floating_bits_plugin)
    stem = row["id"].replace("/", "__")
    for name, contents in row.get("headers", {}).items():
        header = work / name
        header.parent.mkdir(parents=True, exist_ok=True)
        header.write_text(contents + "\n", encoding="utf-8")
    source_file = row.get("source_file")
    if source_file is not None:
        source = (ROOT / source_file).resolve()
        if ROOT not in source.parents or not source.is_file():
            return "EXTRACT", "source_file is outside the repository or missing: " + source_file
    else:
        source = work / (stem + ".c")
    if source_file is None and "source_base64" in row:
        source.write_bytes(base64.b64decode(row["source_base64"], validate=True))
    elif source_file is None:
        source.write_text(row["source"] + "\n", encoding="utf-8")
    native = work / stem
    flags = list(COMPILE_FLAGS)
    if row.get("sanitize"):
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    compiled = run([clang] + flags + ["-I", str(work), str(source), "-o", str(native)] + LINK_FLAGS)
    if compiled.returncode and expected_kind != "extract":
        return "ORACLE", "native compile failed: " + compiled.stderr[-800:]
    if expected_kind == "extract":
        native_run = optimized_run = gcc_run = gcc_optimized_run = sanitized_run = None
        sanitizer_ub = False
    else:
        native_run = run([str(native)], timeout=30)
        optimized = work / (stem + "-o2")
        optimized_compile = run([clang] + [x for x in COMPILE_FLAGS if x != "-O0"] +
                                ["-O2", "-I", str(work), str(source), "-o", str(optimized)] + LINK_FLAGS)
        if optimized_compile.returncode:
            return "ORACLE", "native O2 compile failed: " + optimized_compile.stderr[-800:]
        optimized_run = run([str(optimized)], timeout=30)
        gcc_binary = work / (stem + "-gcc")
        gcc_compile = run([gcc] + GCC_COMPILE_FLAGS + ["-I", str(work),
                            str(source), "-o", str(gcc_binary)] + LINK_FLAGS)
        if gcc_compile.returncode:
            return "ORACLE", "GCC O0 compile failed: " + gcc_compile.stderr[-800:]
        gcc_run = run([str(gcc_binary)], timeout=30)
        gcc_optimized = work / (stem + "-gcc-o2")
        gcc_optimized_compile = run([gcc] + [x for x in GCC_COMPILE_FLAGS if x != "-O0"] +
                                    ["-O2", "-I", str(work), str(source),
                                     "-o", str(gcc_optimized)] + LINK_FLAGS)
        if gcc_optimized_compile.returncode:
            return "ORACLE", "GCC O2 compile failed: " + gcc_optimized_compile.stderr[-800:]
        gcc_optimized_run = run([str(gcc_optimized)], timeout=30)
        sanitized = work / (stem + "-san")
        sanitized_compile = run([clang] + [x for x in COMPILE_FLAGS if x != "-O0"] +
                                ["-O0", "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                                 "-I", str(work), str(source), "-o", str(sanitized)] + LINK_FLAGS)
        if sanitized_compile.returncode:
            return "ORACLE", "sanitizer compile failed: " + sanitized_compile.stderr[-800:]
        sanitized_run = run([str(sanitized)], timeout=30)
        sanitizer_ub = any(marker in sanitized_run.stderr for marker in
                            ("runtime error:", "AddressSanitizer", "UndefinedBehaviorSanitizer"))

    envelope = work / (stem + ".json")
    extracted = run([sys.executable, "extractors/c/extract.py", str(source),
                     "-o", str(envelope)],
                     env=model_env(clang, record_layout_plugin, structured_type_plugin,
                                   floating_bits_plugin))
    if extracted.returncode:
        expected_error = selected(row, "error", record_layout_plugin,
                                  structured_type_plugin, floating_bits_plugin)
        detail = extracted.stderr[-800:]
        return _classify_extraction_failure(
            expected_kind, expected_error, detail, row.get("parser_refusal", False))
    if expected_kind == "extract":
        return "DIVERGE", "extractor accepted a row expected to refuse"
    payload = json.loads(envelope.read_text(encoding="utf-8"))
    checks = list(row.get("envelope_checks", []))
    if record_layout_plugin:
        checks += row.get("layout_envelope_checks", [])
    if structured_type_plugin:
        checks += row.get("structured_envelope_checks", [])
    if floating_bits_plugin:
        checks += row.get("floating_envelope_checks", [])
    problem = check_envelope(payload, checks, row["id"])
    if problem:
        return "EXTRACT", problem
    version = payload.get("frontend", {}).get("version")
    if version != PINNED_VERSION:
        return "EXTRACT", "envelope frontend.version is not pinned: %r" % version

    runner = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
    command = [str(runner)] if runner.exists() else ["lake", "exe", "c-torture-run"]
    model = run(command + ["--single", str(envelope), "512"],
                env=model_env(clang, record_layout_plugin, structured_type_plugin,
                              floating_bits_plugin), timeout=180)
    if expected_kind == "refuse":
        if model.returncode == 3:
            detail = model.stderr.strip() or "native exit %d" % native_run.returncode
            expected_error = selected(row, "error", record_layout_plugin,
                                      structured_type_plugin, floating_bits_plugin)
            if expected_error and expected_error not in detail:
                return "DIVERGE", "expected refusal %r, got %r" % (expected_error, detail)
            return "REFUSE", detail
        if (not sanitizer_ub and not row.get("implementation_defined") and
                not row.get("allow_nondet")):
            native_runs = (native_run, optimized_run, gcc_run, gcc_optimized_run)
            if any(item.returncode != native_runs[0].returncode or
                   item.stdout != native_runs[0].stdout
                   for item in native_runs[1:]):
                return "NONDET", "Clang/GCC O0/O2 native results differ"
        if model.returncode == 0:
            return "DIVERGE", "model returned %s for a refusal row" % model.stdout.strip()
        return "ORACLE", "model runner failed: " + (model.stderr or model.stdout)[-800:]

    if model.returncode != 0:
        return "DIVERGE", "model refused: " + (model.stderr or model.stdout)[-800:]
    if sanitizer_ub:
        return "DIVERGE", "sanitizer reported UB while model returned a value"
    try:
        marker = model.stdout.rfind("ok\t")
        line = model.stdout[marker:].splitlines()[0] if marker >= 0 else ""
        value = int(line.split("\t", 1)[1])
    except (ValueError, IndexError):
        return "DIVERGE", "model did not print an integer: %r" % model.stdout
    expected = int(selected(row, "return_value", record_layout_plugin,
                            structured_type_plugin, floating_bits_plugin))
    native_value = native_run.returncode if native_run.returncode >= 0 else None
    if value != expected or native_value != (expected % 256):
        return "DIVERGE", "model=%d native_exit=%r expected=%d" % (value, native_value, expected)
    if not row.get("implementation_defined"):
        native_runs = (native_run, optimized_run, gcc_run, gcc_optimized_run)
        if any(item.returncode != native_run.returncode or
               item.stdout != native_run.stdout for item in native_runs[1:]):
            return "NONDET", "Clang/GCC O0/O2 native results differ"
    if "expected_stdout" in row:
        marker = model.stdout.rfind("ok\t")
        model_stdout = model.stdout[:marker] if marker >= 0 else ""
        expected_stdout = row["expected_stdout"]
        if (model_stdout != expected_stdout or
                any(item.stdout != expected_stdout for item in
                    (native_run, optimized_run, gcc_run, gcc_optimized_run))):
            return "DIVERGE", "stdout does not match expected output"
    return "MATCH", "model=%d clang/gcc O0/O2 agree" % value


def _cleanup_row_binaries(row, work):
    """Delete every native binary as soon as this row has been classified."""
    stem = row["id"].replace("/", "__")
    for path in work.glob(stem + "*"):
        if path.is_file() and path.suffix not in (".json", ".c"):
            path.unlink(missing_ok=True)


def classify(row, clang, gcc, work, record_layout_plugin=None,
             structured_type_plugin=None, floating_bits_plugin=None):
    try:
        return _classify(row, clang, gcc, work, record_layout_plugin,
                         structured_type_plugin, floating_bits_plugin)
    finally:
        _cleanup_row_binaries(row, work)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--allow-oracle", action="store_true",
                    help="report exploratory ORACLE rows without failing")
    ap.add_argument("--cases", type=Path, default=CASES,
                    help="JSON case file, default harness/c_cases.json")
    ap.add_argument("--id", action="append", dest="ids",
                    help="run only the named case (repeat for several cases)")
    ap.add_argument("--audit-baseline", type=Path,
                    help="allow only the named existing audit-battery reds")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--record-layout-plugin", default=os.environ.get(
        "LEAN_C_RECORD_LAYOUT_PLUGIN"),
        help="Clang plugin for parser-native record and object layouts")
    ap.add_argument("--structured-type-plugin", default=os.environ.get(
        "LEAN_C_STRUCTURED_TYPE_PLUGIN"),
        help="Clang plugin for parser-native recursive QualType observations")
    ap.add_argument("--floating-bits-plugin", default=os.environ.get(
        "LEAN_C_FLOATING_BITS_PLUGIN"),
        help="Clang plugin for parser-native rounded floating literal bits")
    args = ap.parse_args()
    cases_path = args.cases if args.cases.is_absolute() else ROOT / args.cases
    rows = json.loads(cases_path.read_text(encoding="utf-8"))
    if args.ids:
        wanted = set(args.ids)
        rows = [row for row in rows if row["id"] in wanted]
        missing = wanted - {row["id"] for row in rows}
        if missing:
            ap.error("unknown case id(s): " + ", ".join(sorted(missing)))
    clang, detail = oracle()
    print("C oracle:", detail)
    if clang is None:
        counts = {"ORACLE": len(rows)}
        for row in rows:
            print(row["id"] + ": ORACLE " + detail)
        if args.json:
            args.json.write_text(json.dumps({"compiler": detail, "counts": counts}, indent=2) + "\n")
        return 0 if args.allow_oracle else 2
    gcc, gcc_detail = gcc_oracle()
    print("GCC oracle:", gcc_detail)
    if gcc is None:
        if args.json:
            args.json.write_text(json.dumps({"compiler": detail,
                                              "gcc": gcc_detail,
                                              "counts": {"ORACLE": len(rows)}}, indent=2) + "\n")
        return 0 if args.allow_oracle else 2
    counts = {}
    results = {}
    temp_root = os.environ.get("TMPDIR")
    temp_kwargs = {"dir": temp_root} if temp_root else {}
    with tempfile.TemporaryDirectory(prefix="c-diff-", **temp_kwargs) as temp:
        work = Path(temp)
        for row in rows:
            verdict, why = classify(row, clang, gcc, work, args.record_layout_plugin,
                                    args.structured_type_plugin,
                                    args.floating_bits_plugin)
            counts[verdict] = counts.get(verdict, 0) + 1
            results[row["id"]] = {"verdict": verdict, "detail": why}
            print(row["id"] + ": " + verdict + " " + why)
    if args.json:
        args.json.write_text(json.dumps({"compiler": detail, "counts": counts,
                                         "rows": results}, indent=2, sort_keys=True) + "\n")
    audit_baseline_clean = False
    if args.audit_baseline:
        baseline_path = (args.audit_baseline if args.audit_baseline.is_absolute()
                         else ROOT / args.audit_baseline)
        baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
        known_reds = baseline.get("known_reds", baseline)
        by_id = {row["id"]: row for row in rows}

        def satisfied(row, verdict):
            expected = row.get("expect")
            if expected == "match":
                return verdict == "MATCH"
            if expected == "refuse":
                return verdict == "REFUSE"
            if expected == "extract":
                # Containment rows may be refused at the parser boundary.
                # Keep the distinction in the printed verdict while treating
                # the named refusal as the intended green outcome.
                return verdict == "EXTRACT" or (verdict == "REFUSE" and row.get("containment"))
            return False

        stale = [case_id for case_id in known_reds
                 if case_id in results and satisfied(by_id[case_id], results[case_id]["verdict"])]
        unlisted = [case_id for case_id, result in results.items()
                    if not satisfied(by_id[case_id], result["verdict"])
                    and case_id not in known_reds]
        missing = sorted(set(known_reds) - set(results))
        current_reds = sum(not satisfied(by_id[case_id], result["verdict"])
                           for case_id, result in results.items())
        print("audit battery: %d known reds, %d current reds, %d new reds, %d stale reds" %
              (len(known_reds), current_reds, len(unlisted), len(stale)))
        if unlisted:
            print("NEW-RED " + " ".join(sorted(unlisted)))
        if stale:
            print("STALE-RED " + " ".join(sorted(stale)))
        if missing:
            print("NOT-MEASURED " + " ".join(missing))
        if unlisted or stale or missing:
            return 1
        audit_baseline_clean = True
    if audit_baseline_clean:
        return 0 if args.allow_oracle or not counts.get("ORACLE") else 2
    if counts.get("DIVERGE") or counts.get("EXTRACT") or counts.get("TIMEOUT"):
        return 1
    if counts.get("ORACLE") and not args.allow_oracle:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
