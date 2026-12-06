#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [
    "ROW mode=0 q=0", "ROW mode=1 q=100", "ROW mode=2 q=260",
    "ROW mode=3 q=45", "ROW mode=4 q=300", "ROW mode=5 q=300",
    "ROW mode=6 q=256", "ROW mode=7 q=0",
]


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def rows(text):
    return [line for line in text.splitlines() if line.startswith("ROW ")]


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-loop-containment-") as work:
        exe = str(Path(work) / "sim")
        run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
             str(HERE / "loop_bound_containment.sv"),
             str(HERE / "loop_bound_containment_tb.sv")], work)
        got = rows(run([exe], work))
    if got != EXPECTED:
        raise RuntimeError(f"Icarus rows {got} != {EXPECTED}")
    print("Icarus Verilog 13.0: 8 rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-loop-containment-") as work:
            got = rows(run([
                "xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                str(HERE / "loop_bound_containment.sv"),
                str(HERE / "loop_bound_containment_tb.sv")], work))
        if got != EXPECTED:
            raise RuntimeError(f"Xcelium rows {got} != {EXPECTED}")
        print("Xcelium 24.03-s004: 8 rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
