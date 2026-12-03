#!/usr/bin/env python3
"""Receipt for the named recursive-function boundary."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "function_recursive_refuse.sv"
ENVELOPE = HERE / "function_recursive_refuse.sv.json"
EXPECTED = [["a=0", "y=0"], ["a=1", "y=0"], ["a=3", "y=0"]]


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def source_rows(simulator):
    tb = """module tb;
  logic [3:0] a; wire [3:0] y;
  function_recursive_refuse dut(.a(a), .y(y));
  initial begin
    a=4'h0; #1 $display("ROW a=0 y=%h", y);
    a=4'h1; #1 $display("ROW a=1 y=%h", y);
    a=4'h3; #1 $display("ROW a=3 y=%h", y);
    $finish;
  end
endmodule
"""
    with tempfile.TemporaryDirectory(prefix="sv-function-recursive-") as work:
        work = Path(work)
        tb_path = work / "tb.sv"
        tb_path.write_text(tb)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb_path)], cwd=work)
            result = run(["vvp", str(exe)], cwd=work, check=False)
            if result.returncode:
                return None
            output = result.stdout
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(SOURCE), str(tb_path)], cwd=work).stdout
    rows = [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise RuntimeError(f"{simulator}: {rows} != {EXPECTED}")
    return len(rows)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "function_recursive_refuse",
             "--retain-proc-rewrites", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: recursive function REFUSED SubroutineSymbol:recursive")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    iverilog_rows = source_rows("iverilog")
    if iverilog_rows is None:
        print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
              ": runtime crashed on recursive source")
    else:
        print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
              f": {iverilog_rows} source rows MATCH")
    print("Xcelium 24.03-s004: no result claimed (recursive source is refused by the ordinary route)")


if __name__ == "__main__":
    main()
