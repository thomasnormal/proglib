#!/usr/bin/env python3
"""Differential receipt for a typed local in a constant function."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "constant_function_decl.sv"
ENVELOPE = HERE / "constant_function_decl.sv.json"
EXPECTED = [["y=00001000"]]


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(simulator):
    testbench = """module tb;
  wire [7:0] y;
  constant_function_decl dut(.y(y));
  initial begin
    #1 $display("ROW y=%b", y);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-constant-function-decl-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work).stdout)
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(tb)], cwd=work).stdout)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "constant_function_decl",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: typed constant-function declaration admitted; VALUE=8")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    if source_rows("iverilog") != EXPECTED:
        raise RuntimeError("Icarus row mismatch")
    print(run(["iverilog", "-V"]).stdout.splitlines()[0] + ": 1 row MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    if source_rows("xrun") != EXPECTED:
        raise RuntimeError("Xcelium row mismatch")
    print(run(["xrun", "-version"]).stdout.splitlines()[0] + ": 1 row MATCH")


if __name__ == "__main__":
    main()
