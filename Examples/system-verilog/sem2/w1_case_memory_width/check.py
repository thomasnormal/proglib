#!/usr/bin/env python3
"""Check the memory-case-width containment against both pinned simulators."""

from pathlib import Path
import os
import signal
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "harness/sv"))
from xcelium_probe import probe_xcelium  # noqa: E402


def run(args, cwd=ROOT):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


EXPECTED = {
    "d22_memff_nocast": [["0", "z=xx"], ["1", "z=11"],
                          ["2", "z=11"], ["3", "z=10"],
                          ["4", "z=10"], ["5", "z=11"]],
    "d23_memff_nocast_p__W8": [["0", "z=xx"], ["1", "z=11"],
                                ["2", "z=11"], ["3", "z=01"],
                                ["4", "z=01"], ["5", "z=11"]],
    "d23_memff_nocast_p__W40": [["0", "z=xx"], ["1", "z=11"],
                                 ["2", "z=11"], ["3", "z=11"],
                                 ["4", "z=11"], ["5", "z=11"]],
}


def testbench(top, parameter):
    return f'''module w1_case_memory_width_tb;
  logic clk = 0; logic [7:0] a = 0; logic [3:0] i = 4'b0101;
  wire [1:0] z;
  {top} {parameter} dut(.clk(clk), .a(a), .i(i), .z(z));
  initial begin
    #1 $display("ROW 0 z=%b", z);
    a = 8'b10110101; clk = 1; #1 $display("ROW 1 z=%b", z);
    clk = 0; a = 8'b11111111; #1 $display("ROW 2 z=%b", z);
    clk = 1; #1 $display("ROW 3 z=%b", z);
    clk = 0; a = 8'b1x0z0101; #1 $display("ROW 4 z=%b", z);
    clk = 1; #1 $display("ROW 5 z=%b", z);
    $finish;
  end
endmodule
'''


def simulate(simulator, source, top, parameter):
    with tempfile.TemporaryDirectory(prefix="sv-w1-case-width-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench(top, parameter))
        src = str(HERE / source)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "w1_case_memory_width_tb",
                 "-o", str(exe), src, str(tb)], work)
            return rows(run(["vvp", str(exe)], work))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "w1_case_memory_width_tb", src, str(tb)], work))


def main():
    for source in ("d22_memff_nocast.sv", "d23_memff_nocast_p.sv"):
        envelope = HERE / (source + ".json")
        with tempfile.NamedTemporaryFile(suffix=".json") as temp:
            run(["python3", "extractors/sv/extract.py", "--top",
                 source[:-3], "-o", temp.name, str(envelope.with_suffix(""))])
            if Path(temp.name).read_bytes() != envelope.read_bytes():
                raise RuntimeError(f"stale envelope: {envelope}")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: d22 and d23 W=4 are named refusals")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required for this differential check")
    print(run(["iverilog", "-V"]).splitlines()[0])
    jobs = [("d22_memff_nocast.sv", "d22_memff_nocast", "", "d22_memff_nocast"),
            ("d23_memff_nocast_p.sv", "d23_memff_nocast_p", "#(.W(8))",
             "d23_memff_nocast_p__W8"),
            ("d23_memff_nocast_p.sv", "d23_memff_nocast_p", "#(.W(40))",
             "d23_memff_nocast_p__W40")]
    simulators = ["iverilog"]
    if shutil.which("xrun"):
        status, details = probe_xcelium()
        print(details)
        if status == 0:
            simulators.append("xrun")
        elif status == 77:
            print("no Xcelium result: explicit license refusal")
        else:
            raise RuntimeError("Xcelium readiness probe failed")
    for simulator in simulators:
        for source, top, parameter, name in jobs:
            actual = simulate(simulator, source, top, parameter)
            if actual != EXPECTED[name]:
                raise RuntimeError(f"{simulator} {name}: {actual} != {EXPECTED[name]}")
            print(f"{simulator}: {name} {len(actual)} rows MATCH oracle")


if __name__ == "__main__":
    main()
