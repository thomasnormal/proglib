#!/usr/bin/env python3
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "concat_expression_e.sv"
ENVELOPE = HERE / "concat_expression_e.sv.json"
EXPECTED = ["ROW 000000", "ROW 101101", "ROW xxxxxx", "ROW zzzzzz"]
TB = """module tb;
  logic [1:0] a; logic b; logic [2:0] c; wire [5:0] y;
  concat_expression_e dut(.a(a), .b(b), .c(c), .y(y));
  initial begin
    a=2'b00; b=1'b0; c=3'b000; #1 $display(\"ROW %b\", y);
    a=2'b10; b=1'b1; c=3'b101; #1 $display(\"ROW %b\", y);
    a=2'bxx; b=1'bx; c=3'bxxx; #1 $display(\"ROW %b\", y);
    a=2'bzz; b=1'bz; c=3'bzzz; #1 $display(\"ROW %b\", y);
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
    return [line for line in output.splitlines() if line.startswith("ROW ")]

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "concat_expression_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    e_output = run(["lake", "env", "lean", "--run", str(HERE / "oracle.lean")])
    if rows(e_output) != EXPECTED:
        raise RuntimeError(f"E rows: {rows(e_output)}")
    print("E: 4 concatenation rows MATCH")
    for simulator in ("iverilog", "xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-concat-expression-") as td:
            work = Path(td); tb = work / "tb.sv"; tb.write_text(TB)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb)], work)
                output = run(["vvp", str(exe)], work)
                version = run(["iverilog", "-V"], work).splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(SOURCE), str(tb)], work)
                version = run(["xrun", "-version"], work).splitlines()[0]
        if rows(output) != EXPECTED:
            raise RuntimeError(f"{simulator}: {rows(output)} != {EXPECTED}")
        print(f"{version}: 4 rows MATCH")

if __name__ == "__main__":
    main()
