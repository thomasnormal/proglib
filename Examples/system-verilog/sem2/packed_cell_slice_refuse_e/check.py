#!/usr/bin/env python3
"""Differential receipt for a packed-memory slice refusal."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "packed_cell_slice_refuse_e.sv"
ENVELOPE = HERE / "packed_cell_slice_refuse_e.sv.json"
EXPECTED = [
    ["data=0000", "hi=00", "lo=00", "missing=xx"],
    ["data=1111", "hi=11", "lo=11", "missing=xx"],
    ["data=xxxx", "hi=xx", "lo=xx", "missing=xx"],
    ["data=zzzz", "hi=zz", "lo=zz", "missing=xx"],
    ["data=0101", "hi=01", "lo=01", "missing=xx"],
]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


TESTBENCH = """module tb;
  logic [3:0] data;
  wire [1:0] hi, lo, missing_cell;
  packed_cell_slice_refuse_e #(.BASE(4), .CELLS(2)) dut(
    .data(data), .hi(hi), .lo(lo), .missing_cell(missing_cell));
  initial begin
    data = 4'b0000; #1 $display("ROW data=%b hi=%b lo=%b missing=%b", data, hi, lo, missing_cell);
    data = 4'b1111; #1 $display("ROW data=%b hi=%b lo=%b missing=%b", data, hi, lo, missing_cell);
    data = 4'bxxxx; #1 $display("ROW data=%b hi=%b lo=%b missing=%b", data, hi, lo, missing_cell);
    data = 4'bzzzz; #1 $display("ROW data=%b hi=%b lo=%b missing=%b", data, hi, lo, missing_cell);
    data = 4'b0101; #1 $display("ROW data=%b hi=%b lo=%b missing=%b", data, hi, lo, missing_cell);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "packed_cell_slice_refuse_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: exact PartSel:base refusal")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-packed-cell-slice-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
