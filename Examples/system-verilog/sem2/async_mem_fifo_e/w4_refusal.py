#!/usr/bin/env python3
"""Receipt for the narrower parameter point that canonical E refuses."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
SOURCE = ROOT / "Examples/system-verilog/seq_mem/async_mem_fifo.sv"
EXPECTED = [
    ["1", "0", "0011", "0000"],
    ["0", "1", "0001", "0000"],
    ["1", "1", "0001", "0001"],
    ["0", "1", "0010", "0001"],
    ["1", "1", "0010", "0010"],
    ["0", "1", "xxxx", "0010"],
    ["1", "1", "xxxx", "xxxx"],
    ["0", "1", "zzzz", "xxxx"],
    ["1", "1", "zzzz", "zzzz"],
]
TB = '''`timescale 1ns/1ps
module tb;
  logic clk, rstn; logic [3:0] d; wire [3:0] q;
  async_mem_fifo #(.W(4), .N(2)) dut(.clk(clk), .rstn(rstn), .d(d), .q(q));
  task row(input logic c, input logic r, input logic [3:0] v);
    begin clk = c; rstn = r; d = v; #1;
      $display("ROW %b %b %b %b", clk, rstn, d, q);
    end
  endtask
  initial begin
    row(1, 0, 4'd3); row(0, 1, 4'd1); row(1, 1, 4'd1);
    row(0, 1, 4'd2); row(1, 1, 4'd2);
    row(0, 1, 4'bxxxx); row(1, 1, 4'bxxxx);
    row(0, 1, 4'bzzzz); row(1, 1, 4'bzzzz); $finish;
  end
endmodule
'''

def run(args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout

def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]

def main():
    lean = '''import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 asyncMem from "Examples/system-verilog/seq_mem/async_mem_fifo.sv.json"
def result : String := match asyncMem.e 4 2 with
  | .unsupported msg => msg
  | .ok _ => "ADMITTED"
  | .timeout => "TIMEOUT"
#eval result
'''
    with tempfile.NamedTemporaryFile(dir=TMP, mode="w", suffix=".lean") as f:
        f.write(lean)
        f.flush()
        out = run(["lake", "env", "lean", f.name])
    if '"Resize:target-narrower-than-expression"' not in out:
        raise RuntimeError(f"canonical-E refusal changed: {out}")
    print("canonical E W=4,N=2: loud Resize refusal")
    with tempfile.TemporaryDirectory(dir=TMP, prefix="sv-async-mem-w4-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(TB)
        exe = str(Path(work) / "sim")
        run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
             str(SOURCE), str(tb)], cwd=work)
        actual = rows(run(["vvp", exe], cwd=work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print("Icarus Verilog 13.0: 9 rows execute while E refuses")
    with tempfile.TemporaryDirectory(dir=TMP, prefix="sv-async-mem-w4-xrun-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(TB)
        actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                           "-top", "tb", str(SOURCE), str(tb)], cwd=work))
    if actual != EXPECTED:
        raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
    print("Xcelium 24.03-s004: 9 rows execute while E refuses")

if __name__ == "__main__":
    main()
