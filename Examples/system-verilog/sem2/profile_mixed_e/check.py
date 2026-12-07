#!/usr/bin/env python3
"""Differential receipt for an async-reset edge process beside a continuous assign."""
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TMP = ROOT / "tmp"
TMP.mkdir(exist_ok=True)
EXPECTED = [
    ["0", "0", "0", "0", "0"],
    ["0", "1", "1", "0", "0"],
    ["1", "1", "1", "1", "1"],
    ["0", "1", "0", "1", "1"],
    ["1", "1", "0", "0", "0"],
    ["0", "x", "x", "x", "x"],
    ["1", "x", "z", "z", "z"],
    ["0", "z", "1", "z", "z"],
    ["1", "0", "0", "0", "0"],
]

TB = '''`timescale 1ns/1ps
module tb;
  logic clk, rst, d; wire q, y;
  profile_mixed_e dut(.clk(clk), .rst(rst), .d(d), .q(q), .y(y));
  task row(input logic c_i, input logic r_i, input logic d_i);
    begin clk = c_i; rst = r_i; d = d_i; #1;
      $display("ROW %b %b %b %b %b", clk, rst, d, q, y);
    end
  endtask
  initial begin
    row(0, 0, 0); row(0, 1, 1); row(1, 1, 1);
    row(0, 1, 0); row(1, 1, 0);
    row(0, 1'bx, 1'bx); row(1, 1'bx, 1'bz);
    row(0, 1'bz, 1); row(1, 0, 0); $finish;
  end
endmodule
'''


def run(args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    source = HERE / "profile_mixed_e.sv"
    envelope = HERE / "profile_mixed_e.sv.json"
    with tempfile.NamedTemporaryFile(dir=TMP, suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", HERE.name,
             "-o", fresh.name, str(source.relative_to(ROOT))])
        if Path(fresh.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(dir=TMP, prefix="sv-profile-mixed-") as work:
        exe = str(Path(work) / "sim")
        Path(work, "tb.sv").write_text(TB)
        run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
             str(source), str(Path(work) / "tb.sv")], cwd=work)
        actual = rows(run(["vvp", exe], cwd=work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual} != {EXPECTED}")
    print("canonical E: profile_mixed_e agree.lean passed")
    print("Icarus Verilog 13.0: 9 rows MATCH")
    with tempfile.TemporaryDirectory(dir=TMP, prefix="sv-profile-mixed-xrun-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(TB)
        actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                           "-top", "tb", str(source), str(tb)], cwd=work))
    if actual != EXPECTED:
        raise RuntimeError(f"Xcelium: {actual} != {EXPECTED}")
    version = run(["xrun", "-version"], cwd=ROOT).splitlines()[0]
    print(f"{version}: 9 rows MATCH")


if __name__ == "__main__":
    main()
