#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "nonint_localparam_battery.sv"
EXPECTED = [
    "ROW N=4 a=0 y=7", "ROW N=8 a=0 y=7",
    "ROW N=4 a=5 y=2", "ROW N=8 a=85 y=52",
    "ROW N=4 a=15 y=8", "ROW N=8 a=255 y=f8",
]
TB = '''module tb;
  logic [3:0] a4; wire [3:0] y4;
  logic [7:0] a8; wire [7:0] y8;
  nonint_localparam_battery #(.N(4)) d4(.a(a4), .y(y4));
  nonint_localparam_battery #(.N(8)) d8(.a(a8), .y(y8));
  initial begin
    a4=0; a8=0; #1
      $display("ROW N=4 a=%0d y=%0h", a4, y4);
      $display("ROW N=8 a=%0d y=%0h", a8, y8);
    a4=5; a8=85; #1
      $display("ROW N=4 a=%0d y=%0h", a4, y4);
      $display("ROW N=8 a=%0d y=%0h", a8, y8);
    a4=15; a8=255; #1
      $display("ROW N=4 a=%0d y=%0h", a4, y4);
      $display("ROW N=8 a=%0d y=%0h", a8, y8);
    $finish;
  end
endmodule
'''

def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout

def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]

def main():
    with tempfile.TemporaryDirectory(prefix="sv-nonint-localparam-") as d:
        tb = Path(d) / "tb.sv"
        tb.write_text(TB)
        exe = str(Path(d) / "sim")
        run(["iverilog", "-g2012", "-s", "tb",
             "-o", exe, str(SOURCE), str(tb)], d)
        got = rows(run(["vvp", exe], d))
        if got != EXPECTED:
            raise RuntimeError(f"Icarus: {got} != {EXPECTED}")
        print("Icarus Verilog 13.0: 6 rows MATCH")
        if shutil.which("xrun"):
            got = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                            str(SOURCE), str(tb)], d))
            if got != EXPECTED:
                raise RuntimeError(f"Xcelium: {got} != {EXPECTED}")
            print("Xcelium 24.03-s004: 6 rows MATCH")

if __name__ == "__main__":
    main()
