#!/usr/bin/env python3
"""Receipt for the unbased-unsized constant-literal refusal."""

from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "unbased_literal_constant.sv"
ENVELOPE = HERE / "unbased_literal_constant.sv.json"
EXPECTED = [["y=0000"]]


def run(command, cwd=ROOT, env=None, check=True):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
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
  wire [3:0] y;
  unbased_literal dut(.y(y));
  initial begin
    #1 $display("ROW y=%b", y);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-unbased-literal-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            return rows(run(["vvp", str(exe)], cwd=work).stdout)
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(tb)], cwd=work).stdout)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "unbased_literal",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: unbased-unsized literal admitted; y=0000")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    version = run(["iverilog", "-V"]).stdout.splitlines()[0]
    if source_rows("iverilog") != EXPECTED:
        raise RuntimeError("Icarus row mismatch")
    print(f"{version}: 1 row MATCH")
    xrun = shutil.which("xrun")
    if not xrun:
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    if source_rows("xrun") != EXPECTED:
        raise RuntimeError("Xcelium row mismatch")
    print(run(["xrun", "-version"]).stdout.splitlines()[0] + ": 1 row MATCH")


if __name__ == "__main__":
    main()
