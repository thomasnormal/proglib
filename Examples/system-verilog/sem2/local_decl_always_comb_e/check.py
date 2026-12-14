#!/usr/bin/env python3
"""Differential receipt for a block-local temporary in always_comb."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "local_decl_always_comb_e.sv"
ENVELOPE = HERE / "local_decl_always_comb_e.sv.json"
EXPECTED = [["a=0000", "y=0000"], ["a=1010", "y=1010"],
            ["a=xxxx", "y=xxxx"], ["a=zzzz", "y=zzzz"]]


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
  logic [3:0] a;
  wire [3:0] y;
  local_decl_always_comb_e dut(.a(a), .y(y));
  task automatic sample;
    begin #1 $display("ROW a=%b y=%b", a, y); end
  endtask
  initial begin
    a = 4'b0000; sample();
    a = 4'b1010; sample();
    a = 4'bxxxx; sample();
    a = 4'bzzzz; sample();
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "local_decl_always_comb_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: local-declaration always_comb receipt passes")
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-local-decl-comb-") as work:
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
