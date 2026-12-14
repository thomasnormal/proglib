#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "assignment_pattern_const_refuse.sv"
ENVELOPE = HERE / "assignment_pattern_const_refuse.sv.json"

TB = """module tb;
  logic sel;
  assignment_pattern_const_pkg::pair_t y;
  assignment_pattern_const_refuse dut(.sel(sel), .y(y));
  initial begin
    sel = 1'b0; #1; $display("ROW %b %b", sel, y);
    sel = 1'b1; #1; $display("ROW %b %b", sel, y);
    sel = 1'bx; #1; $display("ROW %b %b", sel, y);
    sel = 1'bz; #1; $display("ROW %b %b", sel, y);
    $finish;
  end
endmodule
"""

EXPECTED = [
    ["0", "00000000"],
    ["1", "00010010"],
    ["x", "000x00x0"],
    ["z", "000x00x0"],
]


def run(command, cwd=ROOT):
    return subprocess.run(
        command,
        cwd=cwd,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    ).stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines() if line.startswith("ROW ")]


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: REFUSED AssignmentPattern:element in constant context")

    with tempfile.NamedTemporaryFile("w", suffix=".sv") as tb:
        tb.write(TB)
        tb.flush()
        with tempfile.TemporaryDirectory(prefix="sv-assignment-pattern-const-iv-") as work:
            try:
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(Path(work) / "sim"),
                     str(SOURCE), tb.name], Path(work))
            except subprocess.CalledProcessError:
                print("Icarus Verilog 13.0: faithful typed package assignment-pattern syntax refusal")
            else:
                actual = rows(run([str(Path(work) / "sim")], Path(work)))
                raise RuntimeError(f"Icarus unexpectedly accepted source: {actual}")

        if shutil.which("xrun"):
            with tempfile.TemporaryDirectory(prefix="sv-assignment-pattern-const-xcelium-") as work:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                                   str(SOURCE), tb.name], Path(work)))
            if actual != EXPECTED:
                raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
            print("Xcelium 24.03-s004: 4 source rows (no E comparison claimed)")
        else:
            print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
