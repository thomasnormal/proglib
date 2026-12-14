#!/usr/bin/env python3
"""Differential receipt for constant-function selects and casts."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "constant_function_selects_e.sv"
EXPECTED = ["ROW y=0111"]


def run(command, cwd):
    process = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as envelope:
        run(["python3", "extractors/sv/extract.py", "--top", "constant_function_selects_e",
             "-o", envelope.name, str(SOURCE.relative_to(ROOT))], ROOT)
        if Path(envelope.name).read_bytes() != (HERE / (SOURCE.name + ".json")).read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")], ROOT)
    print("extractor: envelope regenerates byte-identically")
    print("E: canonical load and run for dynamic indexed part-select in constant context")
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            continue
        with tempfile.TemporaryDirectory(prefix="sv-constant-function-selects-", dir=ROOT) as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text((HERE / "constant_function_selects_e_tb.sv").read_text())
            if simulator == "iverilog":
                executable = work / "sim"
                run(["iverilog", "-g2012", "-s", "constant_function_selects_e_tb", "-o",
                     str(executable), str(SOURCE), str(tb)], work)
                output = run(["vvp", str(executable)], work)
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                              "constant_function_selects_e_tb", str(SOURCE), str(tb)], work)
        actual = rows(output)
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{simulator}: 1 row MATCH E")


if __name__ == "__main__":
    main()
