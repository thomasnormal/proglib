#!/usr/bin/env python3
"""Differential receipt for the Active-before-NBA W8 battery."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = {
    "h01_w4_data_assign": ["0", "0", "0", "0"],
    "h02_w4_data_comb": ["0", "0", "0", "0"],
    "h03_w4_data_two_hops": ["1", "1", "1", "1"],
    "h04_w4_clock_assign": ["0", "0", "0", "0"],
    "h05_w4_clock_comb": ["0", "0", "0", "0"],
    "h06_w4_clock_prim": ["0", "0", "0", "0"],
    "h07_w4_clock_child": ["0", "0", "0", "0"],
    "h08_w4_negedge_data_assign": ["1", "1", "1", "1"],
    "h09_w4_data_star": ["x", "x", "0", "0"],
    "f26_blk_derived_noalias": ["x", "x", "0", "0"],
}


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(output):
    return [line.split()[1] for line in output.splitlines()
            if line.startswith("ROW ")]


def test_source(source, simulator):
    top = source.stem
    tb = GATE / (top + ".tb.sv")
    tb.write_text(f'''module tb;
  logic clk, d; logic q;
  {top} dut(.clk(clk), .d(d), .q(q));
  initial begin
    clk=0; d=1; #1; clk=1; #1 $display("ROW %b", q);
    clk=0; d=0; #1; clk=1; #1 $display("ROW %b", q);
    clk=0; d=1'bx; #1; clk=1; #1 $display("ROW %b", q);
    clk=0; d=1'bz; #1; clk=1; #1 $display("ROW %b", q);
    $finish;
  end
endmodule
''')
    if simulator == "iverilog":
        executable = GATE / (top + ".sim")
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(source), str(tb)], GATE)
        output = run(["vvp", str(executable)], GATE)
    else:
        output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "tb", str(source), str(tb)], GATE)
    actual = rows(output)
    if actual != EXPECTED[top]:
        raise RuntimeError(f"{simulator} {top}: {actual} != {EXPECTED[top]}")


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-w8-region-") as gate:
        global GATE
        GATE = Path(gate)
        sources = sorted(HERE.glob("*.sv"))
        for source in sources:
            envelope = source.with_suffix(source.suffix + ".json")
            run(["python3", "extractors/sv/extract.py", "--top", source.stem,
                 "-o", str(GATE / (source.name + ".json")),
                 str(source.relative_to(ROOT))])
            if (GATE / (source.name + ".json")).read_bytes() != envelope.read_bytes():
                raise RuntimeError(f"stale envelope: {envelope}")
            test_source(source, "iverilog")
            if shutil.which("xrun"):
                test_source(source, "xrun")
            print(f"{source.stem}: x/z rows MATCH on Icarus"
                  + (" and Xcelium" if shutil.which("xrun") else ""))
    print("canonical E: Active-before-NBA region-order refusal battery passes")


if __name__ == "__main__":
    main()
