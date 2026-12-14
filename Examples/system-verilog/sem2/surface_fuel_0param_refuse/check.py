#!/usr/bin/env python3
"""Differential receipt for the zero-parameter surface-fuel timeout."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "surface_fuel_0param_refuse.sv"
ENVELOPE = HERE / (SOURCE.name + ".json")
EXPECTED = [
    ["a=000000000000000000000000000000000000",
     "y=000000000000000000000000000000000000"],
    ["a=0123456789abcdef0123456789abcdef0123",
     "y=0123456789abcdef0123456789abcdef0123"],
    ["a=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
     "y=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"],
    ["a=zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz",
     "y=zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"],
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
  logic [143:0] a;
  wire [143:0] y;
  gen_fuel_0param_demo dut(.i_a(a), .o_y(y));
  initial begin
    a = 144'h0; #1 $display("ROW a=%036h y=%036h", a, y);
    a = 144'h0123456789abcdef0123456789abcdef0123; #1 $display("ROW a=%036h y=%036h", a, y);
    a = {144{1'bx}}; #1 $display("ROW a=%036h y=%036h", a, y);
    a = {144{1'bz}}; #1 $display("ROW a=%036h y=%036h", a, y);
    $finish;
  end
endmodule
"""


def check_timeout():
    with tempfile.TemporaryDirectory(prefix="sv-surface-fuel-probe-", dir=ROOT) as work:
        work = Path(work)
        probe = work / "probe.lean"
        probe.write_text(
            "import LeanModels.Sv.Ingest2\n"
            "open LeanModels.Sv LeanModels.Sv.Kernel\n"
            "load_design_sv2 genFuel0Param from "
            f'"{ENVELOPE.relative_to(ROOT)}"\n'
            "#check genFuel0Param.e\n"
        )
        process = subprocess.Popen(
            ["lake", "env", "lean", str(probe)], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            start_new_session=True)
        try:
            output, _ = process.communicate(timeout=20)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            output, _ = process.communicate()
            print("E: REPRO_E_TIMEOUT while forcing genFuel0Param.e")
            return
        raise RuntimeError(
            f"canonical E completed instead of timing out (status {process.returncode}):\n{output}")


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "gen_fuel_0param_demo", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    check_timeout()

    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-surface-fuel-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TESTBENCH)
            if simulator == "iverilog":
                executable = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(executable)], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: 4 source rows MATCH")


if __name__ == "__main__":
    main()
