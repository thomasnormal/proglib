#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_default_differential_e.sv"
ENVELOPE = HERE / "package_default_differential_e.sv.json"
EXPECTED = ["ROW 000 00000", "ROW 101 10001", "ROW xxx xxxxx", "ROW zzz zzzzz"]
TB = """module tb;
  logic [2:0] a; logic [4:0] b;
  wire [2:0] ya; wire [4:0] yb;
  package_default_differential_e dut(.a(a), .b(b), .ya(ya), .yb(yb));
  initial begin
    a=3'b000; b=5'b00000; #1 $display("ROW %b %b", ya, yb);
    a=3'b101; b=5'b10001; #1 $display("ROW %b %b", ya, yb);
    a=3'bxxx; b=5'bxxxxx; #1 $display("ROW %b %b", ya, yb);
    a=3'bzzz; b=5'bzzzzz; #1 $display("ROW %b %b", ya, yb);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "package_default_differential_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    e_output = run(["lake", "env", "lean", "--run", str(HERE / "oracle.lean")])
    if rows(e_output) != EXPECTED:
        raise RuntimeError(f"E rows: {rows(e_output)}")
    print("E: 4 sibling-default rows MATCH")

    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-package-default-differential-") as td:
            work = Path(td)
            tb = work / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                output = run(["vvp", str(exe)], work)
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", str(SOURCE), str(tb)], work)
                version = run(["xrun", "-version"], work).splitlines()[0]
        if rows(output) != EXPECTED:
            raise RuntimeError(f"{simulator}: {rows(output)} != {EXPECTED}")
        print(f"{version}: 4 rows MATCH")


if __name__ == "__main__":
    main()
