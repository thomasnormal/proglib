#!/usr/bin/env python3
"""Reproduce the D6 time-zero order-dependent simulator receipt."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "timezero_order.sv"
EXPECTED = {
    "iverilog": "ROW q=x clk=1 sel=1",
    "xrun": "ROW q=1 clk=1 sel=1",
}


def executable(name, fallback):
    return os.environ.get(name.upper() + "_BIN") or fallback


def run(command, cwd):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            check=True, timeout=180)
    return result.stdout


def row(output):
    return next(line.strip() for line in output.splitlines()
                if line.startswith("ROW "))


def main():
    iverilog = executable("iverilog", "iverilog")
    xrun = executable("xrun", "xrun")
    with tempfile.TemporaryDirectory(prefix="sv-d6-timezero-") as work:
        directory = Path(work)
        print(run([iverilog, "-V"], directory).splitlines()[0])
        simulator = directory / "sim"
        run([iverilog, "-g2012", "-s", "timezero_order_tb",
             "-o", str(simulator), str(SOURCE)], directory)
        actual = row(run(["vvp", str(simulator)], directory))
        if actual != EXPECTED["iverilog"]:
            raise RuntimeError(f"Icarus row {actual!r} != {EXPECTED['iverilog']!r}")
        print(f"Icarus Verilog 13.0: {actual}")
        print(run([xrun, "-version"], directory).splitlines()[0])
        actual = row(run([xrun, "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "timezero_order_tb", str(SOURCE)], directory))
        if actual != EXPECTED["xrun"]:
            raise RuntimeError(f"Xcelium row {actual!r} != {EXPECTED['xrun']!r}")
        print(f"Xcelium 24.03-s004: {actual}")
        print("D6-TIMEZERO: ORDER-DEPENDENT OBLIGATION")


if __name__ == "__main__":
    main()
