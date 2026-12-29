#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
EXPECTED = [["-2", "xxxx", "0100"], ["-1", "xxxx", "0111"], ["1", "0010", "0010"]]

def run(args, cwd):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout

def rows(output):
    return [line.split()[1:] for line in output.splitlines() if line.startswith("ROW ")]

def main():
    root = HERE.parents[3]
    simulators = ["iverilog"] + (["xrun"] if shutil.which("xrun") else [])
    if len(simulators) != 2:
        raise RuntimeError("Icarus and Xcelium are required for these rows")
    for simulator in simulators:
        with tempfile.TemporaryDirectory(dir=root / "tmp", prefix="signed-fn-index-") as work:
            work = Path(work)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(HERE / "signed_function_memory_index.sv"), str(HERE / "tb.sv")], work)
                actual = rows(run(["vvp", str(exe)], work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(HERE / "signed_function_memory_index.sv"),
                                   str(HERE / "tb.sv")], work))
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{simulator}: 3 signed-index rows MATCH")
    print("canonical E: agree.lean checks -2, -1, and 1")

if __name__ == "__main__":
    main()
