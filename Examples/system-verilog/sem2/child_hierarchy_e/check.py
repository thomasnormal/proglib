#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "child_hierarchy_e.sv"
ENVELOPE = HERE / "child_hierarchy_e.sv.json"
EXPECTED = [["a=0", "y=0"], ["a=1", "y=1"], ["a=x", "y=x"], ["a=z", "y=z"]]

def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True, timeout=180).stdout

def rows(output):
    return [line.split()[1:] for line in output.splitlines() if line.startswith("ROW ")]

def main():
    ordinary = run(["python3", "harness/sv/refusal_census.py", "ordinary", str(ENVELOPE)])
    if '"refusals": 0' not in ordinary:
        raise RuntimeError(ordinary)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    tb = """module tb;
  logic a, y;
  child_hierarchy dut(.a(a), .y(y));
  initial begin
    a=1'b0; #1 $display("ROW a=0 y=%b", y);
    a=1'b1; #1 $display("ROW a=1 y=%b", y);
    a=1'bx; #1 $display("ROW a=x y=%b", y);
    a=1'bz; #1 $display("ROW a=z y=%b", y);
    $finish;
  end
endmodule
"""
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        with tempfile.TemporaryDirectory(prefix="sv-child-hierarchy-") as work:
            work = Path(work)
            tb_path = work / "tb.sv"
            tb_path.write_text(tb)
            if simulator == "iverilog":
                exe = work / "sim"
                subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                                str(SOURCE), str(tb_path)], cwd=work, check=True)
                actual = rows(run(["vvp", str(exe)], work))
                version = "Icarus Verilog 13.0"
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb_path)], work))
                version = "Xcelium 24.03-s004"
            if actual != EXPECTED:
                raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
            print(f"{version}: 4 rows MATCH")
    print("ordinary route: scalar child hierarchy admitted and executed")

if __name__ == "__main__":
    main()
