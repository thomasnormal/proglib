#!/usr/bin/env python3
"""Receipt for exact signed-32-bit loop-boundary refusal."""
from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "int32_boundary_loop_refuse.sv"
ENVELOPE = HERE / "int32_boundary_loop_refuse.sv.json"
TB = """module tb;
  wire y;
  int32_boundary_loop dut(.y(y));
  initial begin
    #1 $display("ROW %b", y);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT, timeout=180):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def run_bounded(command, cwd, timeout=5):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        return "timeout", output
    return process.returncode, output


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "int32_boundary_loop", "-o", generated.name, str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: exact ForLoopStatement:int32 range refusal")

    with tempfile.TemporaryDirectory(prefix="sv-int32-boundary-loop-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], cwd=work)
        result, output = run_bounded(["vvp", str(exe)], work)
        if result != "timeout":
            raise RuntimeError(f"Icarus unexpectedly terminated: {result}\n{output}")
    print("Icarus Verilog 13.0: bounded run times out as expected")

    xrun = Path("/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun")
    if not xrun.exists():
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-int32-boundary-loop-xcelium-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        result, output = run_bounded(
            [str(xrun), "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
             str(SOURCE), str(tb)], work)
        if result == "timeout":
            print("Xcelium 24.03-s004: bounded run times out as expected")
        elif result == 0:
            raise RuntimeError(f"Xcelium unexpectedly terminated:\n{output}")
        else:
            raise RuntimeError(f"Xcelium failed before bounded run:\n{output}")


if __name__ == "__main__":
    main()
