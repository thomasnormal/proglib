#!/usr/bin/env python3
"""Differential receipt for the constant-function sized-cast example."""

from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "cast_constant.sv"
ENVELOPE = HERE / "cast_constant.sv.json"

EXPECTED = [
    ["00", "08"],
    ["55", "5d"],
    ["xx", "xx"],
]

TB = """module tb;
  logic [7:0] i;
  wire [7:0] o;
  cast_constant dut(.i(i), .o(o));
  initial begin
    i = 8'h00; #1 $display("ROW %h %h", i, o);
    i = 8'h55; #1 $display("ROW %h %h", i, o);
    i = 8'hxx; #1 $display("ROW %h %h", i, o);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT, timeout=180):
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
        raise RuntimeError(f"{command[0]} timed out:\n{output}")
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{output}")
    return output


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


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "cast_constant",
             "-o", generated.name, str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: constant-function 32-bit cast and fixed offset admission loads")

    with tempfile.TemporaryDirectory(prefix="sv-cast-constant-icarus-") as work:
        work = Path(work)
        testbench = work / "tb.sv"
        testbench.write_text(TB)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(SOURCE), str(testbench)], work)
        actual = rows(run(["vvp", str(executable)], work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus Verilog 13.0: {actual} != {EXPECTED}")
    print("Icarus Verilog 13.0: 3 four-state rows MATCH")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-cast-constant-xcelium-") as work:
        testbench = Path(work) / "tb.sv"
        testbench.write_text(TB)
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(testbench)], work)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    elif rows(output) != EXPECTED:
        raise RuntimeError(f"Xcelium 24.03-s004: {rows(output)} != {EXPECTED}")
    else:
        print("Xcelium 24.03-s004: 3 four-state rows MATCH")


if __name__ == "__main__":
    main()
