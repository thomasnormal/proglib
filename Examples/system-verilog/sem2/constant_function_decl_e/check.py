#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "constant_function_decl_e.sv"
ENVELOPE = HERE / "constant_function_decl_e.sv.json"
EXPECTED = ["ROW 00001000"]
TB = """module tb;
  wire [7:0] y;
  constant_function_decl dut(.y(y));
  initial begin #1 $display("ROW %b", y); $finish; end
endmodule
"""


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "constant_function_decl",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: constant-function local declaration row MATCH")

    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-constant-function-decl-") as td:
            work = Path(td)
            tb = work / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                output = run(["vvp", str(exe)], work)
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", str(SOURCE), str(tb)], work)
                version = run(["xrun", "-version"], work).splitlines()[0]
        if rows(output) != EXPECTED:
            raise RuntimeError(f"{simulator}: {rows(output)} != {EXPECTED}")
        print(f"{version}: 1 row MATCH")


if __name__ == "__main__":
    main()
