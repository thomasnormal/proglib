#!/usr/bin/env python3
"""Issue 12 R18 canonical-E and simulator receipt."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [["N=5", "y=101"], ["N=7", "y=111"]]


def run(args, cwd=ROOT, timeout=240):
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
    return out


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    generated = HERE / "cast_value.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as temp:
        run(["python3", "extractors/sv/extract.py", "--top", "cast_value",
             "-o", temp.name, str((HERE / "cast_value.sv").relative_to(ROOT))])
        if Path(temp.name).read_bytes() != generated.read_bytes():
            raise RuntimeError("extractor envelope is stale")

    run(["lake", "build",
         "Examples.«system-verilog».sem2.issue12_r18_param_cast.agree"])
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: N=5 -> 101, N=7 -> 111")

    tb = Path("tmp/issue12-r18/tb.sv")
    tb.parent.mkdir(parents=True, exist_ok=True)
    tb.write_text('''module cast_value_tb;
  wire [2:0] y5;
  wire [2:0] y7;
  cast_value #(.N(5)) d5(.y(y5));
  cast_value #(.N(7)) d7(.y(y7));
  initial begin
    #1 $display("ROW N=5 y=%b", y5);
    $display("ROW N=7 y=%b", y7);
    $finish;
  end
endmodule
''')
    source = str(HERE / "cast_value.sv")
    tb_source = str(tb.resolve())
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-r18-") as work:
            if simulator == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s", "cast_value_tb", "-o", exe,
                     source, tb_source], work)
                actual = rows(run(["vvp", exe], work))
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "cast_value_tb", source, tb_source], work))
                version = run(["xrun", "-version"]).splitlines()[0]
            if actual != EXPECTED:
                raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
            print(f"{version}: {len(actual)} rows MATCH E")


if __name__ == "__main__":
    main()
