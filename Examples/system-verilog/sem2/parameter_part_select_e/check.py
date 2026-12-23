#!/usr/bin/env python3
"""Differential receipt for a parameter-width packed part-select."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [
    ["W=1", "a=10100101", "y=1"],
    ["W=4", "a=10100101", "y=0101"],
    ["W=8", "a=10100101", "y=10100101"],
]


def run(args, cwd=ROOT, timeout=180):
    proc = subprocess.Popen(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out, err


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    source = HERE / "parameter_part_select_e.sv"
    envelope = HERE / "parameter_part_select_e.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", HERE.name,
             "-o", generated.name, str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E: W=1/4/8 parameter part-select rows accepted")
    testbench = """module tb;
  logic [7:0] a;
  wire y1;
  wire [3:0] y4;
  wire [7:0] y8;
  parameter_part_select_e #(.W(1)) d1(.a(a), .y(y1));
  parameter_part_select_e #(.W(4)) d4(.a(a), .y(y4));
  parameter_part_select_e #(.W(8)) d8(.a(a), .y(y8));
  initial begin
    a = 8'hA5; #1;
    $display("ROW W=1 a=%b y=%b", a, y1);
    $display("ROW W=4 a=%b y=%b", a, y4);
    $display("ROW W=8 a=%b y=%b", a, y8);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-parameter-part-select-",
                                     dir=os.environ.get("TMPDIR")) as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(source), str(tb)], work)
        actual = rows(run(["vvp", str(exe)], work)[0])
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: {actual!r} != {EXPECTED!r}")
    print("Icarus Verilog: 3 rows MATCH")
    if shutil.which("xrun"):
        print("Xcelium available but no run claimed in this receipt")
    else:
        print("Xcelium unavailable; no oracle result claimed")


if __name__ == "__main__":
    main()
