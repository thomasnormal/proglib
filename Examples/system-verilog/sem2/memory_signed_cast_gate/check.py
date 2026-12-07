#!/usr/bin/env python3
"""Differential witness for signed memory-cell cast sign extension."""
from pathlib import Path
import subprocess
import tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["0", "11111111", "xxxxxxxxxxxxxxxx"],
            ["1", "11111111", "1111111111111111"],
            ["0", "11111110", "1111111111111111"],
            ["1", "11111110", "1111111111111110"]]
TB = '''`timescale 1ns/1ps
module tb; logic clk; logic signed [7:0] d; wire [15:0] q;
  memory_signed_cast_gate dut(.clk(clk), .d(d), .q(q));
  task row(input logic c, input logic signed [7:0] v);
    begin clk = c; d = v; #1; $display("ROW %b %b %b", clk, d, q); end
  endtask
  initial begin row(0, -8'sd1); row(1, -8'sd1);
    row(0, -8'sd2); row(1, -8'sd2); $finish; end
endmodule
'''
def run(args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]
def main():
    source = HERE / "memory_signed_cast_gate.sv"
    envelope = HERE / "memory_signed_cast_gate.sv.json"
    with tempfile.NamedTemporaryFile(dir=ROOT / "tmp", suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", HERE.name,
             "-o", fresh.name, str(source.relative_to(ROOT))])
        if Path(fresh.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: 4 signed-memory cast rows MATCH")
    print("public MemCycle: 00000000xxxxxxxx, 0000000011111111, "
          "0000000011111111, 0000000011111110")
    print("public MemCycle wrong-answer origin: 27c44bd85")
    for sim in ("iverilog", "xrun"):
        with tempfile.TemporaryDirectory(dir=ROOT / "tmp", prefix=f"sv-signed-mem-{sim}-") as work:
            tb = Path(work) / "tb.sv"; tb.write_text(TB)
            if sim == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
                     str(source), str(tb)], cwd=work)
                actual = rows(run(["vvp", exe], cwd=work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(source), str(tb)], cwd=work))
        if actual != EXPECTED:
            raise RuntimeError(f"{sim}: {actual} != {EXPECTED}")
        print(f"{sim}: 4 rows MATCH")
    print("MemCycle gate: signed target must preserve this sign extension")
if __name__ == "__main__": main()
