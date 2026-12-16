#!/usr/bin/env python3
"""Differential receipt for a runtime explicit width cast on a packed member slice."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "explicit_cast_runtime.sv"
ENVELOPE = HERE / "explicit_cast_runtime.sv.json"
TB = HERE / "explicit_cast_runtime_tb.sv"
EXPECTED = [["101010101", "001010"], ["111100111", "000011"],
            ["101010100", "000000"], ["1010x1x0x", "00xxx0"],
            ["zzzzzzzzz", "xxxxxx"]]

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

def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "explicit_cast_runtime_demo",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: runtime member-slice explicit cast 5/5 rows MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-explicit-cast-runtime-", dir=os.environ.get("TMPDIR", "/scratch")) as work:
        exe = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(TB)], Path(work))
        actual = rows(run(["vvp", str(exe)], Path(work)))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 5 rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-explicit-cast-runtime-xrun-", dir=os.environ.get("TMPDIR", "/scratch")) as work:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(SOURCE), str(TB)], Path(work)))
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print("Xcelium 24.03-s004: 5 rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")

if __name__ == "__main__":
    main()
