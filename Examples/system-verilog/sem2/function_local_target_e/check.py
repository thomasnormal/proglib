#!/usr/bin/env python3
"""Differential receipt for a scalar local target in an automatic function."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "function_local_target_e.sv"


def run(command, cwd):
    process = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")], ROOT)
    print("canonical E: 1 row MATCH")
    tb = """module tb;
  wire y;
  function_local_target_e dut(.y(y));
  initial begin
    #1 $display("ROW %b", y);
    $finish;
  end
endmodule
"""
    expected = ["ROW 1"]
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            continue
        with tempfile.TemporaryDirectory(prefix="sv-function-local-target-", dir=ROOT) as work:
            work = Path(work)
            tb_path = work / "tb.sv"
            tb_path.write_text(tb)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb_path)], work)
                output = run(["vvp", str(exe)], work)
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                              str(SOURCE), str(tb_path)], work)
        rows = [line for line in output.splitlines() if line.startswith("ROW ")]
        if rows != expected:
            raise RuntimeError(f"{simulator}: {rows} != {expected}")
        version = run(["iverilog", "-V"] if simulator == "iverilog" else ["xrun", "-version"], ROOT)
        print(f"{simulator} {version.splitlines()[0]}: 1 row MATCH")


if __name__ == "__main__":
    main()
