#!/usr/bin/env python3
"""Receipt for the derived-clock blocking/NBA visibility containment."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["x", "1"], ["x", "0"], ["0", "1"],
            ["0", "1"], ["1", "0"], ["1", "1"]]
TB = r'''module tb;
  logic clk, d; logic q, x;
  derived_clock_w8 dut(.clk(clk), .d(d), .q(q), .x(x));
  task row; $display("ROW %b %b", q, x); endtask
  initial begin
    clk=0; d=1; #1; clk=1; #1 row;
    clk=0; d=0; #1; clk=1; #1 row;
    clk=0; d=1; #1; clk=1; #1 row;
    clk=0; d=1; #1; clk=1; #1 row;
    clk=0; d=0; #1; clk=1; #1 row;
    clk=0; d=1; #1; clk=1; #1 row;
    $finish;
  end
endmodule
'''


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def rows(text):
    return [line.split()[1:] for line in text.splitlines()
            if line.startswith("ROW ")]


def main():
    source = HERE / "derived_clock_w8.sv"
    envelope = HERE / "derived_clock_w8.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as f:
        run(["python3", "extractors/sv/extract.py", "--top", HERE.name,
             "-o", f.name, str(source.relative_to(ROOT))])
        if Path(f.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    for sim in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-derived-clock-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TB)
            if sim == "iverilog":
                exe = str(work / "sim")
                run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
                     str(source), str(tb)], work)
                out = run(["vvp", exe], work)
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                           "-top", "tb", str(source), str(tb)], work)
                version = run(["xrun", "-version"]).splitlines()[0]
        if rows(out) != EXPECTED:
            raise RuntimeError(f"{sim}: {rows(out)} != {EXPECTED}")
        print(f"{version}: 6 source rows MATCH")
    print("canonical E: Active-before-NBA region-order admission")


if __name__ == "__main__":
    main()
