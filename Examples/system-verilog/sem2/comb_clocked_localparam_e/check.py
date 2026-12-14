#!/usr/bin/env python3
"""Differential receipt for a localparam-controlled comb-plus-clocked design."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "comb_clocked_localparam_e.sv"
EXPECTED = [
    "ROW 0 xxxx",
    "ROW 0 xxxx",
    "ROW 1 0101",
    "ROW 0 0101",
    "ROW 1 1010",
    "ROW 1 1010",
    "ROW 0 1010",
    "ROW 1 xxxx",
]

TB = """module tb;
  logic clk;
  logic [3:0] a;
  wire [3:0] y;
  comb_clocked_localparam_e #(.W(4)) dut(.clk(clk), .a(a), .y(y));
  initial begin
    clk = 1'b0; a = 4'b0000; #1 $display("ROW %b %b", clk, y);
    a = 4'b0101; #1 $display("ROW %b %b", clk, y);
    clk = 1'b1; #1 $display("ROW %b %b", clk, y);
    clk = 1'b0; a = 4'b1010; #1 $display("ROW %b %b", clk, y);
    clk = 1'b1; #1 $display("ROW %b %b", clk, y);
    a = 4'bxxxx; #1 $display("ROW %b %b", clk, y);
    clk = 1'b0; #1 $display("ROW %b %b", clk, y);
    clk = 1'b1; #1 $display("ROW %b %b", clk, y);
    $finish;
  end
endmodule
"""


def run(command, cwd):
    process = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def simulator_rows(simulator):
    with tempfile.TemporaryDirectory(prefix="sv-comb-clocked-localparam-", dir=ROOT) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb)], work)
            output = run(["vvp", str(exe)], work)
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                          str(SOURCE), str(tb)], work)
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")], ROOT)
    print("canonical E: 8 rows MATCH")
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            continue
        actual = simulator_rows(simulator)
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        version = run(["iverilog", "-V"] if simulator == "iverilog" else ["xrun", "-version"], ROOT)
        print(f"{simulator} {version.splitlines()[0]}: 8 rows MATCH")


if __name__ == "__main__":
    main()
