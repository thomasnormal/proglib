#!/usr/bin/env python3
"""Differential receipt for a computed packed-struct member select."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "member_index_select_runtime_refuse.sv"
ENVELOPE = HERE / "member_index_select_runtime_refuse.sv.json"
EXPECTED = [
    ["item=10101", "y=11001100"],
    ["item=01100", "y=00000000"],
    ["item=11011", "y=11110011"],
    ["item=xxxxx", "y=xxxxxxxx"],
    ["item=zzzzz", "y=xxxxxxxx"],
    ["item=1010x", "y=xx00xx00"],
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
  logic [4:0] item;
  wire [7:0] y;
  member_index_select_runtime_refuse dut(.i_item(item), .o_y(y));
  initial begin
    item = 5'b10101; #1 $display("ROW item=%b y=%b", item, y);
    item = 5'b01100; #1 $display("ROW item=%b y=%b", item, y);
    item = 5'b11011; #1 $display("ROW item=%b y=%b", item, y);
    item = 5'bxxxxx; #1 $display("ROW item=%b y=%b", item, y);
    item = 5'bzzzzz; #1 $display("ROW item=%b y=%b", item, y);
    item = 5'b1010x; #1 $display("ROW item=%b y=%b", item, y);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "member_index_select_runtime_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: computed member index retained")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-member-index-") as work:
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
        print(f"{version}: 6 rows MATCH")


if __name__ == "__main__":
    main()
