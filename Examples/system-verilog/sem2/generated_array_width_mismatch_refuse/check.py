#!/usr/bin/env python3
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "generated_array_width_mismatch_refuse.sv"
ENVELOPE = HERE / "generated_array_width_mismatch_refuse.sv.json"
TB = """module tb;
  logic [15:0] x, taps; wire [7:0] z;
  generated_array_width_mismatch_refuse #(.W(8), .XW(16), .N(1)) dut(.x(x), .taps(taps), .z(z));
  initial begin
    x=16'hffff; taps=16'hffff; #1 $display("ROW %b", z);
    x=16'hxxxx; taps=16'hffff; #1 $display("ROW %b", z);
    x=16'hzzzz; taps=16'hffff; #1 $display("ROW %b", z);
    $finish;
  end
endmodule
"""

def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=300)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        result = run(["python3", "extractors/sv/extract.py", "--top",
                      "generated_array_width_mismatch_refuse", "-o", generated.name,
                      str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    result = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: Resize:target-narrower-than-expression refusal MATCH")
    for simulator in ("iverilog", "xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-generated-array-width-") as td:
            work = Path(td); tb = work / "tb.sv"; tb.write_text(TB)
            if simulator == "iverilog":
                exe = work / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe), str(SOURCE), str(tb)], work)
                output = run(["vvp", str(exe)], work).stdout
                version = run(["iverilog", "-V"], work).stdout.splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb", str(SOURCE), str(tb)], work).stdout
                version = run(["xrun", "-version"], work).stdout.splitlines()[0]
        rows = [line for line in output.splitlines() if line.startswith("ROW ")]
        if rows != ["ROW 00000000", "ROW xxxxxxxx", "ROW xxxxxxxx"]:
            raise RuntimeError(f"{simulator}: {rows}")
        print(f"{version}: source rows {rows} (reference only; E refuses)")

if __name__ == "__main__":
    main()
