#!/usr/bin/env python3
"""Canonical-E and simulator receipt for the parameterized memory FIFO wall."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
SOURCE = ROOT / "Examples/system-verilog/seq_mem/async_mem_fifo.sv"
ENVELOPE = ROOT / "Examples/system-verilog/seq_mem/async_mem_fifo.sv.json"
EXPECTED = [
    ["1", "0", "00000011", "00000000"],
    ["0", "1", "00010001", "00000000"],
    ["1", "1", "00010001", "00010001"],
    ["0", "1", "00100010", "00010001"],
    ["1", "1", "00100010", "00100010"],
    ["0", "1", "xxxxxxxx", "00100010"],
    ["1", "1", "xxxxxxxx", "xxxxxxxx"],
    ["0", "1", "zzzzzzzz", "xxxxxxxx"],
    ["1", "1", "zzzzzzzz", "zzzzzzzz"],
]

TB = '''`timescale 1ns/1ps
module tb;
  logic clk, rstn; logic [7:0] d; wire [7:0] q;
  async_mem_fifo #(.W(8), .N(4)) dut(.clk(clk), .rstn(rstn), .d(d), .q(q));
  task row(input logic c, input logic r, input logic [7:0] v);
    begin clk = c; rstn = r; d = v; #1;
      $display("ROW %b %b %b %b", clk, rstn, d, q);
    end
  endtask
  initial begin
    row(1, 0, 8'd3); row(0, 1, 8'd17); row(1, 1, 8'd17);
    row(0, 1, 8'd34); row(1, 1, 8'd34);
    row(0, 1, 8'bxxxxxxxx); row(1, 1, 8'bxxxxxxxx);
    row(0, 1, 8'bzzzzzzzz); row(1, 1, 8'bzzzzzzzz); $finish;
  end
endmodule
'''


def run(args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def canonical_rows():
    lean = '''import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 asyncMem from "Examples/system-verilog/seq_mem/async_mem_fifo.sv.json"
def rows : Res (List String) := do
  let d ← asyncMem.e 8 4
  let ss ← runCoreMemRows d d.initial [
    [("clk", LVec.ofNat 1 1), ("rstn", LVec.ofNat 1 0), ("d", LVec.ofNat 8 3)],
    [("clk", LVec.ofNat 1 0), ("rstn", LVec.ofNat 1 1), ("d", LVec.ofNat 8 17)],
    [("clk", LVec.ofNat 1 1), ("rstn", LVec.ofNat 1 1), ("d", LVec.ofNat 8 17)],
    [("clk", LVec.ofNat 1 0), ("rstn", LVec.ofNat 1 1), ("d", LVec.ofNat 8 34)],
    [("clk", LVec.ofNat 1 1), ("rstn", LVec.ofNat 1 1), ("d", LVec.ofNat 8 34)],
    [("clk", LVec.ofNat 1 0), ("rstn", LVec.ofNat 1 1), ("d", LVec.lit "xxxxxxxx")],
    [("clk", LVec.ofNat 1 1), ("rstn", LVec.ofNat 1 1), ("d", LVec.lit "xxxxxxxx")],
    [("clk", LVec.ofNat 1 0), ("rstn", LVec.ofNat 1 1), ("d", LVec.lit "zzzzzzzz")],
    [("clk", LVec.ofNat 1 1), ("rstn", LVec.ofNat 1 1), ("d", LVec.lit "zzzzzzzz")]]
  .ok (ss.map fun s => SvState.showSignal (CoreMemState.view d s) "q")
#eval rows
'''
    with tempfile.NamedTemporaryFile(dir=TMP, mode="w", suffix=".lean") as f:
        f.write(lean)
        f.flush()
        out = run(["lake", "env", "lean", f.name])
    last = out
    expected = '["00000000", "00000000", "00010001", "00010001", "00100010", "00100010", "xxxxxxxx", "xxxxxxxx", "zzzzzzzz"]'
    if expected not in last:
        raise RuntimeError(f"canonical-E output mismatch: {out}")


def main():
    with tempfile.NamedTemporaryFile(dir=TMP, suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", "async_mem_fifo",
             "-o", fresh.name, str(SOURCE.relative_to(ROOT))])
        if Path(fresh.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    canonical_rows()
    print("canonical E: 9 rows MATCH")
    for sim in ("iverilog", "xrun"):
        with tempfile.TemporaryDirectory(dir=TMP, prefix=f"sv-async-mem-{sim}-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(TB)
            if sim == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
                     str(SOURCE), str(tb)], cwd=work)
                actual = rows(run(["vvp", exe], cwd=work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], cwd=work))
        if actual != EXPECTED:
            raise RuntimeError(f"{sim}: {actual} != {EXPECTED}")
        version_cmd = ["iverilog", "-V"] if sim == "iverilog" else ["xrun", "-version"]
        print(f"{run(version_cmd).splitlines()[0]}: 9 rows MATCH")


if __name__ == "__main__":
    main()
