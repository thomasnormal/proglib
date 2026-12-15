#!/usr/bin/env python3
"""Differential receipt for a fixed-width byte cast into a 2-state value."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXPECTED = [
    "ROW 0 y=00000001",
    "ROW 1 y=11111111",
    "ROW 2 y=00000000",
    "ROW 3 y=00000000",
]


def run(args, cwd=ROOT):
    proc = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=240)
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{proc.stdout}")
    return proc.stdout


def testbench():
    return '''module two_state_cast_fixed_tb;
  logic [7:0] a;
  wire [7:0] y;
  two_state_cast_fixed dut(.a(a), .y(y));
  initial begin
    a=8'h01; #1 $display("ROW 0 y=%b", y);
    a=8'hff; #1 $display("ROW 1 y=%b", y);
    a=8'bxxxxxxxx; #1 $display("ROW 2 y=%b", y);
    a=8'bzzzzzzzz; #1 $display("ROW 3 y=%b", y);
    $finish;
  end
endmodule
'''


def main():
    generated = HERE / "two_state_cast_fixed.sv.json"
    with tempfile.NamedTemporaryFile(suffix=".json") as temp:
        run(["python3", "extractors/sv/extract.py", "--top",
             "two_state_cast_fixed", "-o", temp.name,
             str((HERE / "two_state_cast_fixed.sv").relative_to(ROOT))])
        if Path(temp.name).read_bytes() != generated.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    expected = [line for line in run(["lake", "env", "lean", "--run",
                                      str(HERE / "oracle.lean")]).splitlines()
                if line.startswith("ROW ")]
    if expected != EXPECTED:
        raise RuntimeError(f"E: {expected} != {EXPECTED}")
    print("extractor: envelope regenerates byte-identically")
    print(f"canonical E: {len(expected)} rows MATCH")
    source = str(HERE / "two_state_cast_fixed.sv")
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            continue
        with tempfile.TemporaryDirectory(prefix="sv-two-state-cast-fixed-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(testbench())
            if simulator == "iverilog":
                exe = str(Path(work) / "sim")
                run(["iverilog", "-g2012", "-s", "two_state_cast_fixed_tb",
                     "-o", exe, source, str(tb)], work)
                actual = [line for line in run(["vvp", exe], work).splitlines()
                          if line.startswith("ROW ")]
                version = run(["iverilog", "-V"]).splitlines()[0]
            else:
                actual = [line for line in run(
                    ["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                     "two_state_cast_fixed_tb", source, str(tb)], work).splitlines()
                          if line.startswith("ROW ")]
                version = run(["xrun", "-version"]).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH canonical E")


if __name__ == "__main__":
    main()
