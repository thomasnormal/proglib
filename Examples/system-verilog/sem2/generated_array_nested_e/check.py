#!/usr/bin/env python3
"""Differential receipt for nested genvar-indexed packed selects."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generated_array_nested_e.sv"
ENVELOPE = HERE / "generated_array_nested_e.sv.json"
EXPECTED = [
    ["zero", "y=00000000"], ["a5", "y=10100101"],
    ["taps", "y=10111001"], ["x", "y=xxxxxxxx"],
    ["ztaps", "y=xxxxxxx1"],
]
TB = """module tb;
  logic [7:0] x, taps; wire [7:0] y;
  generated_array_nested_e #(.W(8)) dut(.x(x), .taps(taps), .y(y));
  initial begin
    taps=8'h00; x=8'h00; #1 $display("ROW zero y=%b", y);
    x=8'ha5; #1 $display("ROW a5 y=%b", y);
    taps=8'h3c; x=8'h81; #1 $display("ROW taps y=%b", y);
    taps=8'ha5; x=8'hxx; #1 $display("ROW x y=%b", y);
    taps=8'hzz; x=8'h55; #1 $display("ROW ztaps y=%b", y);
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
    return [line.split()[1:] for line in output.splitlines() if line.startswith("ROW ")]

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generated_array_nested_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if '"refusals": 0' not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: nested generated-array select loads and runs")
    tools = [("Icarus Verilog 13.0", "iverilog")]
    if shutil.which("xrun"):
        tools.append(("Xcelium 24.03-s004", "xrun"))
    for version, simulator in tools:
        with tempfile.TemporaryDirectory(prefix="sv-generated-nested-") as work:
            tb = Path(work) / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                exe = Path(work) / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], work)
                actual = rows(run(["vvp", str(exe)], work))
            else:
                actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                   "-top", "tb", str(SOURCE), str(tb)], work))
        if actual != EXPECTED:
            raise RuntimeError(f"{simulator}: {actual} != {EXPECTED}")
        print(f"{version}: 5 rows MATCH")

if __name__ == "__main__":
    main()
