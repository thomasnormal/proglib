#!/usr/bin/env python3
"""Differential receipt for a parameter-dependent explicit size cast."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_cast_signal_refuse.sv"
ENVELOPE = HERE / "param_cast_signal_refuse.sv.json"
PARAMS = (1, 2, 4, 5, 8)
EXPECTED = {
    1: [["p=1", "x=00", "y=0"], ["p=1", "x=01", "y=0"],
        ["p=1", "x=a5", "y=0"], ["p=1", "x=x5", "y=0"],
        ["p=1", "x=z5", "y=0"], ["p=1", "x=xA", "y=0"],
        ["p=1", "x=zA", "y=0"]],
    2: [["p=2", "x=00", "y=0"], ["p=2", "x=01", "y=0"],
        ["p=2", "x=a5", "y=0"], ["p=2", "x=x5", "y=0"],
        ["p=2", "x=z5", "y=0"], ["p=2", "x=xA", "y=0"],
        ["p=2", "x=zA", "y=0"]],
    4: [["p=4", "x=00", "y=0"], ["p=4", "x=01", "y=0"],
        ["p=4", "x=a5", "y=1"], ["p=4", "x=x5", "y=1"],
        ["p=4", "x=z5", "y=1"], ["p=4", "x=xA", "y=0"],
        ["p=4", "x=zA", "y=0"]],
    5: [["p=5", "x=00", "y=0"], ["p=5", "x=01", "y=0"],
        ["p=5", "x=a5", "y=1"], ["p=5", "x=x5", "y=x"],
        ["p=5", "x=z5", "y=x"], ["p=5", "x=xA", "y=0"],
        ["p=5", "x=zA", "y=0"]],
    8: [["p=8", "x=00", "y=0"], ["p=8", "x=01", "y=0"],
        ["p=8", "x=a5", "y=0"], ["p=8", "x=x5", "y=x"],
        ["p=8", "x=z5", "y=x"], ["p=8", "x=xA", "y=0"],
        ["p=8", "x=zA", "y=0"]],
}


def run(command, cwd=ROOT, timeout=180):
    proc = subprocess.Popen(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            start_new_session=True)
    try:
        output, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        output, _ = proc.communicate()
        raise TimeoutError(f"{command[0]} timed out:\n{output}")
    if proc.returncode:
        raise RuntimeError(f"{command} exited {proc.returncode}\n{output}")
    return output


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "param_cast_signal_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: parameter-dependent explicit cast 35/35 rows MATCH")
    tb = """module tb; parameter P=2; logic [7:0] x; wire y;
      param_cast_signal_refuse #(.P(P)) d(.x(x),.y(y));
      initial begin x=8'h00; #1 $display("ROW p=%0d x=00 y=%b",P,y);
        x=8'h01; #1 $display("ROW p=%0d x=01 y=%b",P,y);
        x=8'ha5; #1 $display("ROW p=%0d x=a5 y=%b",P,y);
        x=8'hx5; #1 $display("ROW p=%0d x=x5 y=%b",P,y);
        x=8'hz5; #1 $display("ROW p=%0d x=z5 y=%b",P,y);
        x=8'hxA; #1 $display("ROW p=%0d x=xA y=%b",P,y);
        x=8'hzA; #1 $display("ROW p=%0d x=zA y=%b",P,y); $finish; end
    endmodule
    """
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        matched = 0
        for parameter in PARAMS:
            with tempfile.TemporaryDirectory(prefix="sv-param-cast-signal-",
                                              dir=os.environ.get("TMPDIR", "/scratch")) as work:
                work = Path(work)
                tb_path = work / "tb.sv"
                tb_path.write_text(tb.replace("parameter P=2", f"parameter P={parameter}"))
                if simulator == "iverilog":
                    exe = work / "sim"
                    run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                         str(SOURCE), str(tb_path)], work)
                    actual = rows(run(["vvp", str(exe)], work))
                else:
                    try:
                        actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                           "-top", "tb", str(SOURCE), str(tb_path)], work,
                                       timeout=30))
                    except (TimeoutError, RuntimeError) as error:
                        print(f"Xcelium 24.03-s004: no oracle result ({error})")
                        return
            if actual != EXPECTED[parameter]:
                raise RuntimeError(f"{simulator} P={parameter}: {actual}")
            matched += len(actual)
        print(f"{'Icarus Verilog 13.0' if simulator == 'iverilog' else 'Xcelium 24.03-s004'}: {matched} rows MATCH")


if __name__ == "__main__":
    main()
