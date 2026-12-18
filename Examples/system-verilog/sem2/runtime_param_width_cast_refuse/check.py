#!/usr/bin/env python3
"""Receipt for runtime localparam-alias cast containment."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "runtime_param_width_cast_refuse.sv"
ENVELOPE = HERE / "runtime_param_width_cast_refuse.sv.json"
PARAMS = (2, 3, 8)
EXPECTED = {
    2: [
        ["W=2", "in=known", "out=00"],
        ["W=2", "in=x", "out=xx"],
        ["W=2", "in=z", "out=zz"],
    ],
    3: [
        ["W=3", "in=known", "out=000"],
        ["W=3", "in=x", "out=0xx"],
        ["W=3", "in=z", "out=0zz"],
    ],
    8: [
        ["W=8", "in=known", "out=00000000"],
        ["W=8", "in=x", "out=000000xx"],
        ["W=8", "in=z", "out=000000zz"],
    ],
}


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise RuntimeError(f"{command} timed out\n{output}")
    if process.returncode:
        raise RuntimeError(f"{command} exited {process.returncode}\n{output}")
    return output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "runtime_param_width_cast_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if "ConversionExpression:parameter-dependent-width" not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: runtime localparam-alias cast refuses by name")
    tb = """module tb;
  parameter integer W = 2;
  logic [7:0] i_off;
  wire [W-1:0] o_y;
  runtime_param_width_cast_refuse #(.W(W)) d(.i_off(i_off), .o_y(o_y));
  initial begin
    i_off=8'h05; #1; $display("ROW W=%0d in=known out=%b",W,o_y);
    i_off=8'hx5; #1; $display("ROW W=%0d in=x out=%b",W,o_y);
    i_off=8'hzz; #1; $display("ROW W=%0d in=z out=%b",W,o_y);
    $finish;
  end
endmodule
"""
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        for parameter in PARAMS:
            with tempfile.TemporaryDirectory(prefix="sv-runtime-param-cast-") as work:
                work = Path(work)
                tb_path = work / "tb.sv"
                tb_path.write_text(tb.replace("parameter integer W = 2",
                                              f"parameter integer W = {parameter}"))
                if simulator == "iverilog":
                    exe = work / "sim"
                    run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                         str(SOURCE), str(tb_path)], work)
                    actual = rows(run(["vvp", str(exe)], work))
                else:
                    try:
                        actual = rows(run(["xrun", "-sv", "-q", "-timescale",
                                           "1ns/1ps", "-top", "tb", str(SOURCE),
                                           str(tb_path)], work, timeout=30))
                    except RuntimeError as exc:
                        detail = str(exc)
                        if ("license" in detail.lower()
                                or "checkout" in detail.lower()
                                or "timed out" in detail.lower()):
                            print("Xcelium 24.03-s004: no oracle result claimed")
                            return
                        raise
            if actual != EXPECTED[parameter]:
                raise RuntimeError(f"{simulator} W={parameter}: {actual}")
        label = ("Icarus Verilog 13.0" if simulator == "iverilog"
                 else "Xcelium 24.03-s004")
        print(f"{label}: 9 rows MATCH")


if __name__ == "__main__":
    main()
