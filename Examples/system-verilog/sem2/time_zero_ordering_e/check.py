#!/usr/bin/env python3
"""Check the current schedule-obligation time-zero boundary."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "time_zero_ordering_e.sv"
ENVELOPE = HERE / "time_zero_ordering_e.sv.json"

TESTBENCH = r'''module time_zero_ordering_e_tb;
  logic clk, d;
  wire comb_value, registered_value;
  time_zero_ordering_e dut(.clk(clk), .d(d), .comb_value(comb_value),
                           .registered_value(registered_value));
  task automatic row(input integer index);
    $display("ROW %0d comb=%b registered=%b", index, comb_value, registered_value);
  endtask
  initial begin
    clk = 1'b0; d = 1'b0; #1 row(0);
    clk = 1'b1; #1 row(1);
    clk = 1'b0; d = 1'b1; #1 row(2);
    clk = 1'b1; #1 row(3);
    $finish;
  end
endmodule
'''


def run(args, cwd=ROOT, check=True):
    result = subprocess.run(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    result = []
    for line in output.splitlines():
        if line.startswith("ROW "):
            fields = line.split()[2:]
            result.append([field.split("=", 1)[1] for field in fields])
    return result


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as temporary:
        run(["python3", "extractors/sv/extract.py", "--top",
             "time_zero_ordering_e", "-o", temporary.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(temporary.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: schedule obligations and aligned rows MATCH")

    expected = [["0", "x"], ["0", "0"], ["0", "0"], ["1", "1"]]
    sources = [str(SOURCE)]

    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-time-zero-ordering-") as work:
            work = Path(work)
            testbench = work / "tb.sv"
            testbench.write_text(TESTBENCH)
            executable = work / "sim"
            run(["iverilog", "-g2012", "-s", "time_zero_ordering_e_tb",
                 "-o", str(executable)] + sources + [str(testbench)], work)
            output = run(["vvp", str(executable)], work).stdout
        if rows(output) != expected:
            raise RuntimeError(f"Icarus rows {rows(output)} != {expected}")
        print("Icarus Verilog 13.0: 4 source rows MATCH")
    else:
        print("no Icarus result: iverilog unavailable")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-time-zero-ordering-xrun-") as work:
            work = Path(work)
            testbench = work / "tb.sv"
            testbench.write_text(TESTBENCH)
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "time_zero_ordering_e_tb"] + sources +
                         [str(testbench)], work, check=False)
        if result.returncode:
            raise RuntimeError(f"Xcelium exited {result.returncode}\n{result.stdout}")
        if rows(result.stdout) != expected:
            raise RuntimeError(f"Xcelium rows {rows(result.stdout)} != {expected}")
        print("Xcelium 24.03-s004: 4 source rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
