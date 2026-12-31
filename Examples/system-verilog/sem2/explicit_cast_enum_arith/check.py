#!/usr/bin/env python3
"""Differential receipt for arithmetic over package enum constants."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "explicit_cast_enum_arith.sv"
ENVELOPE = HERE / "explicit_cast_enum_arith.sv.json"
TB = HERE / "explicit_cast_enum_arith_tb.sv"
EXPECTED = [["3", "1", "0"], ["d", "0", "1"], ["f", "0", "0"]]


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
            answer.append([field.split("=", 1)[1] for field in fields[1:]])
    return answer


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "explicit_cast_enum_arith",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: arithmetic enum explicit cast 3/3 rows MATCH")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    with tempfile.TemporaryDirectory(prefix="sv-enum-arith-", dir=os.environ.get("TMPDIR")) as work:
        exe = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(TB)], Path(work))
        actual = rows(run(["vvp", str(exe)], Path(work)))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 3 rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-enum-arith-xrun-", dir=os.environ.get("TMPDIR")) as work:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                               str(SOURCE), str(TB)], Path(work)))
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print("Xcelium: 3 rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
