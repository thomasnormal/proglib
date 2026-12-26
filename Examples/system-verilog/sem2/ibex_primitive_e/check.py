#!/usr/bin/env python3
"""Differential receipt for the scalar primitive dependency family."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "ibex_primitive_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [
    "ROW 0 0 0", "ROW 0 1 0", "ROW 1 0 0", "ROW 1 1 1",
    "ROW x 0 0", "ROW z 1 x", "ROW x z x",
]
TB = """module tb;
  logic left, right, result;
  ibex_primitive_e dut(.left(left), .right(right), .result(result));
  task row(input logic aa, input logic bb);
    begin left = aa; right = bb; #1 $display("ROW %b %b %b", left, right, result); end
  endtask
  initial begin
    row(1'b0, 1'b0); row(1'b0, 1'b1); row(1'b1, 1'b0);
    row(1'b1, 1'b1); row(1'bx, 1'b0); row(1'bz, 1'b1);
    row(1'bx, 1'bz); $finish;
  end
endmodule
"""


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def run_capture(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=180)


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as fresh:
        run(["python3", "extractors/sv/extract.py", "--top", "ibex_primitive_e",
             "-o", fresh.name, str(SOURCE.relative_to(ROOT))])
        if fresh.read() != ENVELOPE.read_bytes():
            raise RuntimeError("checked-in envelope differs from Slang extraction")
    run(["lake", "build", "Examples.«system-verilog».sem2.ibex_primitive_e.agree"])
    print("extractor: envelope regenerates byte-identically")
    print("E: symbolic route REFUSE PrimitiveInstanceSymbol:non-net-output; Icarus rejects variable primitive output")
    with tempfile.TemporaryDirectory(prefix="sv-ibex-primitive-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        executable = work / "sim"
        iverilog = run_capture(["iverilog", "-g2012", "-s", "tb", "-o",
                                str(executable), str(SOURCE), str(tb)], work)
        if iverilog.returncode == 0:
            raise RuntimeError("Icarus unexpectedly accepted the primitive output variable")
        if "cannot be driven by a primitive" not in iverilog.stdout:
            raise RuntimeError(f"unexpected Icarus refusal: {iverilog.stdout}")
        version = run(["iverilog", "-V"], work).splitlines()[0]
        print(f"{version}: expected source refusal for primitive output variable")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-ibex-primitive-") as work:
            work = Path(work)
            tb = work / "tb.sv"
            tb.write_text(TB)
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                               "-top", "tb", str(SOURCE), str(tb)], work))
            version = run(["xrun", "-version"], work).splitlines()[0]
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: {actual!r} != {EXPECTED!r}")
        print(f"{version}: extension accepts the clause-28-invalid variable output; rows MATCH E (symbolic route refuses by §28/§6.5)")
    else:
        print("Xcelium 24.03-s004: unavailable")


if __name__ == "__main__":
    main()
