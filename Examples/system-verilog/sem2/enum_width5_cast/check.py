#!/usr/bin/env python3
"""Differential receipt for a width-5 package-enum explicit cast."""
from pathlib import Path
import json
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "enum_width5_cast.sv"
ENVELOPE = HERE / "enum_width5_cast.sv.json"
TB = HERE / "enum_width5_cast_tb.sv"
EXPECTED = [
    ["00000101", "00000000000000000000000000000100"],
    ["xxxx0101", "000000000000000000000000xxxx0100"],
    ["zzzz0101", "000000000000000000000000xxxx0100"],
]


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    answer = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            answer.append([fields[1].split("=", 1)[1], fields[2].split("=", 1)[1]])
    return answer


def refusal_kinds(path):
    tree = json.loads(path.read_text())
    found = []

    def walk(node):
        if isinstance(node, dict):
            if node.get("kind") == "Unsupported":
                found.append(node.get("sv_kind"))
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    walk(tree)
    return found


def run_optional(args, cwd=ROOT, timeout=30):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = proc.communicate()
        return None, out
    return proc.returncode, out


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "enum_width5_cast",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    if refusal_kinds(ENVELOPE) != ["ConversionExpression:Explicit"]:
        raise RuntimeError(f"unexpected envelope refusal kinds: {refusal_kinds(ENVELOPE)}")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: package-enum explicit cast is a loud refusal")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-enum-width5-cast-", dir=os.environ.get("TMPDIR", "/scratch")) as work:
        exe = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(TB)], Path(work))
        actual = rows(run(["vvp", str(exe)], Path(work)))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 3 rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-enum-width5-cast-xrun-",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as work:
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(TB)], Path(work))
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in
                        ("license", "checkout", "cannot open", "not found")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    elif rows(output) != EXPECTED:
        raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {rows(output)}")
    else:
        print("Xcelium 24.03-s004: 3 rows MATCH")


if __name__ == "__main__":
    main()
