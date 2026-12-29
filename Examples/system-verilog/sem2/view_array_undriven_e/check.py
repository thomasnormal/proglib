#!/usr/bin/env python3
"""Oracle row for an undriven unpacked net element."""
from pathlib import Path
import shutil
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
SOURCE = HERE / "view_array_undriven_e.sv"
ENVELOPE = HERE / "view_array_undriven_e.sv.json"
TB = r'''module tb;
  logic clk; logic [3:0] a; logic [3:0] y0, y1;
  view_array_undriven_e dut(.clk(clk), .a(a), .y0(y0), .y1(y1));
  initial begin clk = 0; a = 4'b1010; #1 clk = 1; #1 clk = 0; #1
    $display("ROW cycle y0=%b y1=%b", y0, y1); $finish; end
endmodule
'''
EXPECTED = ["ROW cycle y0=1010 y1=zzzz"]
def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True).stdout
def main():
    retained = ENVELOPE.read_bytes()
    with tempfile.NamedTemporaryFile(suffix=".json") as out:
        run(["python3", "extractors/sv/extract.py", "--top", "view_array_undriven_e",
             "-o", out.name, str(SOURCE)], HERE.parents[3])
        if Path(out.name).read_bytes() != retained: raise SystemExit("committed envelope is stale")
    if shutil.which("iverilog") is None:
        print("Icarus: unavailable; no oracle result claimed"); return
    with tempfile.TemporaryDirectory(prefix="sv-view-array-undriven-", dir="/dev/shm") as td:
        work = Path(td); tb = work / "tb.sv"; tb.write_text(TB)
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(work / "sim.vvp"), str(SOURCE), str(tb)], work)
        rows = [x for x in run(["vvp", str(work / "sim.vvp")], work).splitlines() if x.startswith("ROW ")]
    if rows != EXPECTED: raise SystemExit(f"Icarus rows mismatch: {rows!r} != {EXPECTED!r}")
    print("Icarus: 1 row MATCH")
    if shutil.which("xrun") is None:
        print("Xcelium: unavailable; no oracle result claimed"); return
    with tempfile.TemporaryDirectory(prefix="sv-view-array-undriven-xrun-", dir="/dev/shm") as td:
        work = Path(td); tb = work / "tb.sv"; tb.write_text(TB)
        rows = [x for x in run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(SOURCE), str(tb)], work).splitlines() if x.startswith("ROW ")]
    if rows != EXPECTED: raise SystemExit(f"Xcelium rows mismatch: {rows!r} != {EXPECTED!r}")
    print("Xcelium: 1 row MATCH")
if __name__ == "__main__": main()
