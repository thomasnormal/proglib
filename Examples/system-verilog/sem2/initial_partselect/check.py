#!/usr/bin/env python3
"""Differential receipt for an initial packed part-select."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "initial_partselect.sv"
ENVELOPE = HERE / "initial_partselect.sv.json"


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(simulator):
    testbench = """module tb;
  logic [7:0] a;
  wire [3:0] y;
  initial_partselect dut(.a(a), .y(y));
  initial begin
    a = 8'h3c; #1 $display("ROW a=3c y=%b", y);
    a = 8'hx5; #1 $display("ROW a=x5 y=%b", y);
    a = 8'hz5; #1 $display("ROW a=z5 y=%b", y);
    $finish;
  end
endmodule
"""
    expected = [["a=3c", "y=xxxx"], ["a=x5", "y=xxxx"],
                ["a=z5", "y=xxxx"]]
    with tempfile.TemporaryDirectory(prefix="sv-initial-partselect-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            actual = rows(run(["vvp", str(exe)], cwd=work).stdout)
        else:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                               "-top", "tb", str(SOURCE), str(tb)], cwd=work).stdout)
    if actual != expected:
        raise RuntimeError(f"{simulator}: {actual} != {expected}")
    return len(actual)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "initial_partselect",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: initial part-select admitted; 3 rows")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
          f": {source_rows('iverilog')} rows MATCH")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    print(run(["xrun", "-version"]).stdout.splitlines()[0] +
          f": {source_rows('xrun')} rows MATCH")


if __name__ == "__main__":
    main()
