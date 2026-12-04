#!/usr/bin/env python3
"""Receipt for a fixed-width reduction in a constant expression."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "constant_reduction.sv"
ENVELOPE = HERE / "constant_reduction.sv.json"

def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=True, timeout=180)

def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]

def source_rows(sim):
    tb = """module tb; wire y; constant_reduction dut(.y(y)); initial begin #1 $display(\"ROW y=%b\", y); $finish; end endmodule\n"""
    with tempfile.TemporaryDirectory(prefix="sv-constant-reduction-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        if sim == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb_path)], work)
            return rows(run(["vvp", str(exe)], work).stdout)
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(SOURCE), str(tb_path)], work).stdout)

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "constant_reduction", "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    expected = ["ROW y=1"]
    if source_rows("iverilog") != expected:
        raise RuntimeError("Icarus row mismatch")
    print("Icarus Verilog 13.0: 1 row MATCH")
    try:
        if source_rows("xrun") != expected:
            raise RuntimeError("Xcelium row mismatch")
        print("Xcelium 24.03-s004: 1 row MATCH")
    except FileNotFoundError:
        print("Xcelium 24.03-s004: no result (binary unavailable)")
    print("ordinary route: fixed-width reduction admitted; FLAG=1")

if __name__ == "__main__":
    main()
