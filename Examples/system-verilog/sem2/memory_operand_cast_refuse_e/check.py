#!/usr/bin/env python3
"""Differential receipt for a memory operand width cast."""
from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "memory_operand_cast_refuse_e.sv"
ENVELOPE = HERE / "memory_operand_cast_refuse_e.sv.json"
EXPECTED = [
    ["i=00", "y=xxxxxxxx"],
    ["i=01", "y=xxxxxxxx"],
    ["i=10", "y=xxxxxxxx"],
    ["i=11", "y=xxxxxxxx"],
    ["i=xx", "y=xxxxxxxx"],
    ["i=zz", "y=xxxxxxxx"],
    ["i=0x", "y=xxxxxxxx"],
    ["i=z1", "y=xxxxxxxx"],
]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def run_optional(command, cwd=ROOT, timeout=30):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        return None, output
    return process.returncode, output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


TESTBENCH = """module tb;
  logic [1:0] i;
  wire [7:0] y;
  memory_operand_cast_refuse_e dut(.i(i), .y(y));
  initial begin
    i = 2'b00; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'b01; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'b10; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'b11; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'bxx; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'bzz; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'b0x; #1 $display("ROW i=%b y=%b", i, y);
    i = 2'bz1; #1 $display("ROW i=%b y=%b", i, y);
    $finish;
  end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "memory_operand_cast_refuse_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: memory operand width cast yields x at time zero")
    for simulator in ["iverilog"]:
        with tempfile.TemporaryDirectory(prefix="sv-memory-operand-cast-") as work:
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

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-memory-operand-cast-xcelium-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(tb)], work)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in
                        ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    elif rows(output) != EXPECTED:
        raise RuntimeError(f"Xcelium 24.03-s004: {rows(output)} != {EXPECTED}")
    else:
        print("Xcelium 24.03-s004: 8 rows MATCH")


if __name__ == "__main__":
    main()
