#!/usr/bin/env python3
"""Differential receipt for the packed-struct port wall family."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "ibex_struct_port_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [
    "ROW 00000 0000",
    "ROW 10101 1010",
    "ROW xxxxz xxxx",
    "ROW zzzzx zzzz",
]
TB = """module tb;
  logic [4:0] source;
  logic [3:0] result;
  ibex_struct_port_e dut(.source(source), .result(result));
  task row(input logic [4:0] value);
    begin source = value; #1 $display("ROW %b %b", source, result); end
  endtask
  initial begin
    row(5'b00000);
    row(5'b10101);
    row(5'bxxxxz);
    row(5'bzzzzx);
    $finish;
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
        run(["python3", "extractors/sv/extract.py", "--top", "ibex_struct_port_e",
             "-o", fresh.name, str(SOURCE.relative_to(ROOT))])
        if fresh.read() != ENVELOPE.read_bytes():
            raise RuntimeError("checked-in envelope differs from Slang extraction")
    run(["lake", "build", "Examples.«system-verilog».sem2.ibex_struct_port_e.agree"])
    print("extractor: envelope regenerates byte-identically")
    print("E: 4 rows MATCH: 0000, 1010, xxxx, zzzz")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-ibex-struct-port-") as work:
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
        print(f"{version}: 4 rows MATCH E")


if __name__ == "__main__":
    main()
