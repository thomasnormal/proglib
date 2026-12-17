#!/usr/bin/env python3
"""Receipt for a child localparam whose explicit size cast depends on DEPTH."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "child_param_cast_e.sv"
ENVELOPE = HERE / "child_param_cast_e.sv.json"
EXPECTED = [
    ["00000000", "00000111"],
    ["00000001", "00000110"],
    ["11111111", "11111000"],
    ["xxxxxxxx", "xxxxxxxx"],
    ["zzzzzzzz", "xxxxxxxx"],
]
TB = """module tb;
  logic [7:0] i_d;
  wire [7:0] o_q;
  p3_parent dut(.i_d(i_d), .o_q(o_q));
  initial begin
    i_d = 8'b00000000; #1 $display("ROW %b %b", i_d, o_q);
    i_d = 8'b00000001; #1 $display("ROW %b %b", i_d, o_q);
    i_d = 8'b11111111; #1 $display("ROW %b %b", i_d, o_q);
    i_d = 8'bxxxxxxxx; #1 $display("ROW %b %b", i_d, o_q);
    i_d = 8'bzzzzzzzz; #1 $display("ROW %b %b", i_d, o_q);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=300)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "p3_parent",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: child localparam cast envelope regenerates byte-identically")
    print("E: child DEPTH=8 explicit-size-cast rows MATCH")

    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        with tempfile.TemporaryDirectory(prefix="sv-child-param-cast-") as work:
            work = Path(work)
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
        actual = rows(output)
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: {len(actual)} rows MATCH")


if __name__ == "__main__":
    main()
