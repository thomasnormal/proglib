#!/usr/bin/env python3
"""Oracle rows for a fixed unpacked net view."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "view_array_e.sv"
ENVELOPE = HERE / "view_array_e.sv.json"
TB = r'''module tb;
  logic clk;
  logic [1:0] i;
  logic [7:0] d;
  logic [3:0] y, child_y, static0, static1;
  view_array_e dut(.clk(clk), .d(d), .i(i), .y(y), .child_y(child_y),
                   .static0(static0), .static1(static1));
  task cycle(input [8*8-1:0] label);
    #1 clk = 1; #1 clk = 0; #1
    $display("ROW %0s y=%b child=%b s0=%b s1=%b", label, y, child_y, static0, static1);
  endtask
  initial begin
    clk = 0; d = 8'b10110011; i = 2'b00; cycle("i0");
    d = 8'b01011010; i = 2'b01; cycle("i1");
    i = 2'bxx; cycle("ix");
    i = 2'b10; cycle("i2");
    $finish;
  end
endmodule
'''
EXPECTED = [
    "ROW i0 y=0011 child=0011 s0=0011 s1=1011",
    "ROW i1 y=0101 child=0101 s0=1010 s1=0101",
    "ROW ix y=xxxx child=xxxx s0=1010 s1=0101",
    "ROW i2 y=xxxx child=xxxx s0=1010 s1=0101",
]

def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True).stdout

def main():
    retained = ENVELOPE.read_bytes()
    with tempfile.NamedTemporaryFile(suffix=".json") as out:
        run(["python3", "extractors/sv/extract.py", "--top", "view_array_e",
             "-o", out.name, str(SOURCE)], HERE.parents[3])
        if Path(out.name).read_bytes() != retained:
            raise SystemExit("committed envelope is stale")
    if shutil.which("iverilog") is None:
        print("Icarus: unavailable; no oracle result claimed")
    else:
        with tempfile.TemporaryDirectory(prefix="sv-view-array-", dir="/dev/shm") as td:
            work = Path(td)
            tb = work / "tb.sv"
            tb.write_text(TB)
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(work / "sim.vvp"),
                 str(SOURCE), str(tb)], work)
            text = run(["vvp", str(work / "sim.vvp")], work)
        rows = [line for line in text.splitlines() if line.startswith("ROW ")]
        if rows != EXPECTED:
            raise SystemExit(f"Icarus rows mismatch: {rows!r} != {EXPECTED!r}")
        print("Icarus: 4 rows MATCH")
    if shutil.which("xrun") is None:
        print("Xcelium: unavailable; no oracle result claimed")
    else:
        with tempfile.TemporaryDirectory(prefix="sv-view-array-xrun-", dir="/dev/shm") as td:
            work = Path(td)
            tb = work / "tb.sv"
            tb.write_text(TB)
            text = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                        str(SOURCE), str(tb)], work)
        rows = [line for line in text.splitlines() if line.startswith("ROW ")]
        if rows != EXPECTED:
            raise SystemExit(f"Xcelium rows mismatch: {rows!r} != {EXPECTED!r}")
        print("Xcelium: 4 rows MATCH")

if __name__ == "__main__":
    main()
