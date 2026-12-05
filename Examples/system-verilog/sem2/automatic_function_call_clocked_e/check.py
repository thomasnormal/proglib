#!/usr/bin/env python3
"""Differential receipt for an automatic function call in an edge process."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "automatic_function_call_clocked_e.sv"
ENVELOPE = HERE / "automatic_function_call_clocked_e.sv.json"


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(simulator, width):
    x_bits = "x" * width
    testbench = f"""module tb;
  logic clk; logic [{width-1}:0] d; wire [{width-1}:0] q;
  automatic_function_call_clocked_e #(.W({width})) dut(.clk(clk), .d(d), .q(q));
  initial begin
    clk=0; d={width}'h0; #1 $display(\"ROW w={width} d=0 q=%h\", q);
    d={width}'h01234567; clk=1; #1 $display(\"ROW w={width} d=known q=%h\", q);
    clk=0; d={width}'b{x_bits}; #1 $display(\"ROW w={width} d=x q=%h\", q);
    clk=1; #1 $display(\"ROW w={width} d=xedge q=%h\", q);
    $finish;
  end
endmodule
"""
    expected = [[f"w={width}", "d=0", "q=xxxxxxxx" if width == 32 else "q=xx"],
                [f"w={width}", "d=known", "q=e6a2c480" if width == 32 else "q=00"],
                [f"w={width}", "d=x", "q=e6a2c480" if width == 32 else "q=00"],
                [f"w={width}", "d=xedge", "q=xxxxxxxx" if width == 32 else "q=00"]]
    with tempfile.TemporaryDirectory(prefix="sv-automatic-function-clocked-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(testbench)
        if simulator == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(tb)], cwd=work)
            output = run(["vvp", str(exe)], cwd=work).stdout
        else:
            # This design contains an edge-triggered process.  Xcelium's
            # one-shot command otherwise leaves the interactive xmsim
            # prompt open after elaboration, so explicitly run and exit.
            input_script = work / "xrun.input"
            input_script.write_text("run\nexit\n")
            output = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                          "-top", "tb", "-input", str(input_script),
                          str(SOURCE), str(tb)], cwd=work).stdout
    actual = rows(output)
    if actual != expected:
        raise RuntimeError(f"{simulator} W={width}: {actual} != {expected}")
    return len(actual)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "automatic_function_call_clocked_e",
             "--retain-proc-rewrites", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: W=32 admitted; W=8 REFUSED Resize:target-narrower-than-expression")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    for width in (32, 8):
        print(run(["iverilog", "-V"]).stdout.splitlines()[0] +
              f": W={width} {source_rows('iverilog', width)} rows MATCH")
    if shutil.which("xrun"):
        for width in (32, 8):
            print(run(["xrun", "-version"]).stdout.splitlines()[0] +
                  f": W={width} {source_rows('xrun', width)} rows MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
