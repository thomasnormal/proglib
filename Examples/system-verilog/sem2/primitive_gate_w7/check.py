#!/usr/bin/env python3
"""Differential receipt for the clause-28 nand/nor primitive family."""

from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "primitive_gate_w7.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = ["ROW 0 0 1 1", "ROW 0 1 1 0", "ROW 1 0 1 0",
            "ROW 1 1 0 0", "ROW x 0 1 x", "ROW z 1 x 0",
            "ROW x z x x"]
TB = """module tb;
  logic a, b;
  wire y, z;
  primitive_gate_w7 dut(.a(a), .b(b), .y(y), .z(z));
  task row(input logic aa, input logic bb);
    begin a = aa; b = bb; #1 $display("ROW %b %b %b %b", a, b, y, z); end
  endtask
  initial begin
    row(1'b0, 1'b0); row(1'b0, 1'b1); row(1'b1, 1'b0);
    row(1'b1, 1'b1); row(1'bx, 1'b0); row(1'bz, 1'b1);
    row(1'bx, 1'bz); $finish;
  end
endmodule
"""


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", "primitive_gate_w7",
             "-o", fresh.name, str(SOURCE.relative_to(ROOT))])
        if fresh.read() != ENVELOPE.read_bytes():
            raise RuntimeError("checked-in envelope differs from Slang extraction")
    run(["lake", "build", "Examples.«system-verilog».sem2.primitive_gate_w7.agree"])
    print("extractor: envelope regenerates byte-identically")
    print("E: 7 rows MATCH: 11, 10, 10, 00, 1x, x0, xx")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-primitive-gates-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                executable = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(executable)], work))
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
                version = run(["xrun", "-version"], work).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual!r} != {EXPECTED!r}")
        print(f"{version}: 7 rows MATCH E")


if __name__ == "__main__":
    main()
