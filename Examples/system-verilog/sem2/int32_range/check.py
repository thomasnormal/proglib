#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "int32_range.sv"
ENVELOPE = HERE / "int32_range.sv.json"
EXPECTED = [["y=110000000000000000000000000000000"]]


def run(command, cwd=ROOT):
    process = subprocess.run(command, cwd=cwd, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             timeout=180, check=False)
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{process.stdout}")
    return process.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def testbench():
    return """module tb;
  logic [32:0] y;
  int32_range dut(.y(y));
  initial begin #1 $display(\"ROW y=%b\", y); $finish; end
endmodule
"""


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "int32_range",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: signed int32 boundary expression row MATCH")
    with tempfile.TemporaryDirectory(prefix="sv-int32-range-") as work:
        tb = Path(work) / "tb.sv"
        tb.write_text(testbench())
        exe = str(Path(work) / "sim")
        run(["iverilog", "-g2012", "-s", "tb", "-o", exe,
             str(SOURCE), str(tb)], work)
        output = run(["vvp", exe], work)
    if rows(output) != EXPECTED:
        raise RuntimeError(f"Icarus: {rows(output)} != {EXPECTED}")
    print("Icarus Verilog 13.0: one source row MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-int32-range-xcelium-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(testbench())
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], work)
        if rows(output) != EXPECTED:
            raise RuntimeError(f"Xcelium: {rows(output)} != {EXPECTED}")
        print("Xcelium 24.03-s004: one source row MATCH")


if __name__ == "__main__":
    main()
