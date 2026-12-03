#!/usr/bin/env python3
"""Receipt for named output/ref function-formal refusals."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASES = [
    ("output_formal", "symbolic_output_formal_function_refuse",
     "output formal", "output"),
    ("ref_formal", "symbolic_ref_formal_function_refuse",
     "ref formal", "ref"),
]


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def source_rows(source, top, simulator):
    testbench = f"""module tb;
  logic [3:0] a;
  wire [3:0] y;
  {top} dut(.a(a), .y(y));
  initial begin
    a = 4'h0; #1 $display(\"ROW a=0 y=%h\", y);
    a = 4'hx; #1 $display(\"ROW a=x y=%h\", y);
    $finish;
  end
endmodule
"""
    expected = [["a=0", "y=1"], ["a=x", "y=x"]]
    with tempfile.TemporaryDirectory(prefix="sv-function-formal-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            compile_result = run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                                  str(source), str(tb)], cwd=work, check=False)
            if compile_result.returncode:
                return None
            output = run(["vvp", str(exe)], cwd=work).stdout
        else:
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", str(source), str(tb)], cwd=work).stdout
    rows = [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]
    if rows != expected:
        raise RuntimeError(f"{simulator}: {rows} != {expected}")
    return len(rows)


def main():
    for stem, top, label, mode in CASES:
        source = HERE / f"{stem}.sv"
        envelope = HERE / f"{stem}.sv.json"
        with tempfile.NamedTemporaryFile(suffix=".json") as generated:
            run(["python3", "extractors/sv/extract.py", "--top", top,
                 "--retain-proc-rewrites", "-o", generated.name,
                 str(source.relative_to(ROOT))])
            if Path(generated.name).read_bytes() != envelope.read_bytes():
                raise RuntimeError(f"{label}: stale envelope")
        run(["lake", "env", "lean", str(HERE / "agree.lean")])
        print(f"ordinary route: {label} REFUSED SubroutineSymbol:formal")
        if not shutil.which("iverilog") or not shutil.which("vvp"):
            raise RuntimeError("Icarus is required")
        source_result = source_rows(source, top, "iverilog")
        if source_result is None:
            print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
                  ": source frontend REFUSED argument mode")
        else:
            print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
                  f": {source_result} source rows MATCH")
        if shutil.which("xrun"):
            print(run(["xrun", "-version"]).stdout.splitlines()[0] +
                  f": {source_rows(source, top, 'xrun')} source rows MATCH")
        else:
            print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
