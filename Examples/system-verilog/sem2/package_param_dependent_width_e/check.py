#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_param_dependent_width_e.sv"
ENVELOPE = HERE / "package_param_dependent_width_e.sv.json"
EXPECTED = ["ROW 00000000 10000001", "ROW 10101010 00101011", "ROW xxxxxxxx xxxxxxxx"]
TB = """module tb;
  logic [7:0] x; wire [7:0] y;
  package_param_dependent_width_e dut(.x(x), .y(y));
  initial begin
    x=8'h00; #1 $display("ROW %b %b", x, y);
    x=8'hAA; #1 $display("ROW %b %b", x, y);
    x=8'hxx; #1 $display("ROW %b %b", x, y);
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


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "package_param_dependent_width_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    for simulator in ["iverilog"] + (["xrun"] if shutil.which("xrun") else []):
        with tempfile.TemporaryDirectory(prefix="sv-pkg-dependent-width-") as td:
            tb = Path(td) / "tb.sv"
            tb.write_text(TB)
            if simulator == "iverilog":
                exe = Path(td) / "sim"
                run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                     str(SOURCE), str(tb)], td)
                output = run(["vvp", str(exe)], td)
                version = run(["iverilog", "-V"], td).splitlines()[0]
            else:
                output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", str(SOURCE), str(tb)], td)
                version = run(["xrun", "-version"], td).splitlines()[0]
        rows = [line for line in output.splitlines() if line.startswith("ROW ")]
        if rows != EXPECTED:
            raise RuntimeError(f"{simulator}: {rows} != {EXPECTED}")
        print(f"{version}: 3 rows MATCH")


if __name__ == "__main__":
    main()
