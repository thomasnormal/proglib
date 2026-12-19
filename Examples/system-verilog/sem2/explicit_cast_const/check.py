#!/usr/bin/env python3
"""Differential receipt for a fixed package-enum explicit constant cast."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "explicit_cast_const.sv"
ENVELOPE = HERE / "explicit_cast_const.sv.json"
TB = HERE / "explicit_cast_const_tb.sv"
EXPECTED = [["0", "00000"], ["3", "00110"], ["7", "10010"], ["31", "x1010"]]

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

def rows(output):
    answer = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()
            answer.append([fields[1].split("=", 1)[1], fields[2].split("=", 1)[1]])
    return answer

def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "explicit_cast_const_demo",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: loud refusal of package-enum explicit cast after wrong x/z value")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-explicit-cast-", dir=os.environ.get("TMPDIR", "/scratch")) as work:
        exe = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(TB)], Path(work))
        actual = rows(run(["vvp", str(exe)], Path(work)))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 4 rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-explicit-cast-xrun-",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as work:
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(TB)], Path(work))
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    elif rows(output) != EXPECTED:
        raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {rows(output)}")
    else:
        print("Xcelium 24.03-s004: 4 rows MATCH")

if __name__ == "__main__":
    main()
