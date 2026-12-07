#!/usr/bin/env python3
from pathlib import Path
import subprocess, tempfile
HERE = Path(__file__).resolve().parent
EXPECTED = ["x x", "0 x", "0 0", "0 0", "0 0", "x 0", "x x", "x x", "x x"]
TB = '''module tb; logic clk,en,d; logic q,y;
latch_edge_e dut(.clk(clk),.en(en),.d(d),.q(q),.y(y));
task row(input logic c_i, input logic en_i, input logic d_i); begin clk=c_i; en=en_i; d=d_i; #1 $display("ROW %b %b",q,y); end endtask
initial begin
 row(0,0,0); row(0,1,0); row(1,1,0); row(0,0,1); row(1,0,1);
 row(0,1,1'bx); row(1,1,1'bx); row(0,0,1'bz); row(1,0,1'bz); $finish;
end endmodule'''
for sim in ("iverilog", "xrun"):
  with tempfile.TemporaryDirectory(prefix="sv-latch-edge-") as td:
    tb = Path(td) / "tb.sv"; tb.write_text(TB)
    if sim == "iverilog":
      exe = Path(td) / "sim"
      subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(HERE / "latch_edge_e.sv"), str(tb)], cwd=td, check=True)
      out = subprocess.run(["vvp", str(exe)], cwd=td, check=True, text=True, stdout=subprocess.PIPE).stdout
    else:
      out = subprocess.run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(HERE / "latch_edge_e.sv"), str(tb)], cwd=td, check=True, text=True, stdout=subprocess.PIPE).stdout
    rows = [" ".join(line.split()[1:]) for line in out.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED: raise SystemExit(f"{sim}: {rows} != {EXPECTED}")
    print(f"{sim}: 9 rows MATCH")
