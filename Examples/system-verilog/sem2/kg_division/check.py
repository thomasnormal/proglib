#!/usr/bin/env python3
"""Differential receipt for an untyped parameter quotient in a generate bound."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "kg_division.sv"
EXPECTED = [
    "ROW K=4 G=2 a=0 b=0",
    "ROW K=8 G=3 a=165 b=165",
    "ROW K=4 G=2 a=15 b=15",
    "ROW K=8 G=3 a=90 b=90",
]
TB = """module tb;
  logic [3:0] a4; wire [3:0] b4;
  logic [7:0] a8; wire [7:0] b8;
  kg_division #(.K(4), .G(2)) d4(.a(a4), .b(b4));
  kg_division #(.K(8), .G(3)) d8(.a(a8), .b(b8));
  initial begin
    a4 = 0; a8 = 8'd165; #1;
    $display("ROW K=4 G=2 a=%0d b=%0d", a4, b4);
    $display("ROW K=8 G=3 a=%0d b=%0d", a8, b8);
    a4 = 15; a8 = 8'd90; #1;
    $display("ROW K=4 G=2 a=%0d b=%0d", a4, b4);
    $display("ROW K=8 G=3 a=%0d b=%0d", a8, b8);
    $finish;
  end
endmodule
"""


def run(cmd, cwd):
    result = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.TemporaryDirectory(prefix="sv-kg-division-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(TB)
        exe = str(Path(work) / "sim")
        iverilog = shutil.which("iverilog")
        if iverilog is None:
            raise RuntimeError("Icarus Verilog 13.0 is required")
        run([iverilog, "-g2012", "-s", "tb", "-o", exe, str(SOURCE), str(tb)], work)
        actual = rows(run(["vvp", exe], work))
        if actual != EXPECTED:
            raise RuntimeError(f"Icarus Verilog 13.0: {actual} != {EXPECTED}")
        print("Icarus Verilog 13.0: 4 rows MATCH")
        if shutil.which("xrun"):
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                               "tb", str(SOURCE), str(tb)], work))
            if actual != EXPECTED:
                raise RuntimeError(f"Xcelium 24.03-s004: {actual} != {EXPECTED}")
            print("Xcelium 24.03-s004: 4 rows MATCH")


if __name__ == "__main__":
    main()
