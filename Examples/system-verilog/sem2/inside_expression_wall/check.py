#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "inside_expression_wall.sv"
ENVELOPE = HERE / "inside_expression_wall.sv.json"
EXPECTED_XCELIUM = ["ROW 1", "ROW 1", "ROW 0", "ROW x"]
TB = """module tb;
  logic [1:0] state; wire y;
  repro_inside_forms dut(.state(state), .y(y));
  initial begin
    state=2'b00; #1 $display("ROW %b", y);
    state=2'b01; #1 $display("ROW %b", y);
    state=2'b10; #1 $display("ROW %b", y);
    state=2'bxx; #1 $display("ROW %b", y);
    $finish;
  end
endmodule
"""


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "repro_inside_forms",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: named InsideExpression refusal MATCH")

    iverilog = shutil.which("iverilog")
    if iverilog:
        with tempfile.TemporaryDirectory(prefix="sv-inside-wall-") as td:
            tb = Path(td) / "tb.sv"
            tb.write_text(TB)
            result = run([iverilog, "-g2012", "-s", "tb", "-o", str(Path(td) / "sim"),
                          str(SOURCE), str(tb)], td, check=False)
        if result.returncode == 0 or "inside" not in result.stdout.lower():
            raise RuntimeError("Icarus should retain its explicit inside frontend refusal")
        version = run([iverilog, "-V"], ROOT).stdout.splitlines()[0]
        print(f"{version}: source refusal recorded ({result.stdout.strip().splitlines()[-1]})")
    else:
        print("Icarus Verilog 13.0: no oracle result claimed (binary unavailable)")

    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-inside-wall-") as td:
            tb = Path(td) / "tb.sv"
            tb.write_text(TB)
            result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb)], td)
            actual = rows(result.stdout)
            version = run(["xrun", "-version"], ROOT).stdout.splitlines()[0]
        if actual != EXPECTED_XCELIUM:
            raise RuntimeError(f"Xcelium rows {actual} != {EXPECTED_XCELIUM}")
        print(f"{version}: 4 source rows MATCH")
    else:
        print("Xcelium 24.03-s004: no oracle result claimed (binary unavailable)")


if __name__ == "__main__":
    main()
