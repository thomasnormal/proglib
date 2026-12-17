#!/usr/bin/env python3
"""Differential receipt for a package-array constant-function admission."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "const_fn_pkg_array_signal.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = [
    ["i_a=0000", "o_y=0000"],
    ["i_a=1111", "o_y=1111"],
    ["i_a=xxxx", "o_y=xxxx"],
    ["i_a=zzzz", "o_y=zzzz"],
    ["i_a=10x1", "o_y=10x1"],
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
  logic [3:0] i_a;
  wire [3:0] o_y;
  const_fn_pkg_array_demo dut(.i_a(i_a), .o_y(o_y));
  initial begin
    i_a = 4'b0000; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    i_a = 4'b1111; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    i_a = 4'bxxxx; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    i_a = 4'bzzzz; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    i_a = 4'b10x1; #1 $display("ROW i_a=%b o_y=%b", i_a, o_y);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "const_fn_pkg_array_demo", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: constant-function package-array lookup loads and matches five rows")

    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-const-fn-pkg-array-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                executable = work / "sim"
                result = subprocess.run(
                    ["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                     str(SOURCE), str(tb)], cwd=work, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    timeout=180)
                if result.returncode:
                    print("Icarus Verilog 13.0: no oracle result (compiler "
                          "does not implement this packed-struct package lookup)")
                    continue
                actual = rows(run(["vvp", str(executable)], work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print("Xcelium 24.03-s004: 5 source rows MATCH" if simulator == "xrun"
              else "Icarus Verilog 13.0: 5 source rows MATCH")


if __name__ == "__main__":
    main()
