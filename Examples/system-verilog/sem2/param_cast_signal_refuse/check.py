#!/usr/bin/env python3
"""Receipt for parameter-dependent explicit-cast containment."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_cast_signal_refuse.sv"
ENVELOPE = HERE / "param_cast_signal_refuse.sv.json"
PARAMS = (1, 2, 4, 5)
EXPECTED = {
    1: [["p=1", "x=00", "y=0"], ["p=1", "x=01", "y=0"], ["p=1", "x=a5", "y=0"]],
    2: [["p=2", "x=00", "y=0"], ["p=2", "x=01", "y=0"], ["p=2", "x=a5", "y=0"]],
    4: [["p=4", "x=00", "y=0"], ["p=4", "x=01", "y=0"], ["p=4", "x=a5", "y=1"]],
    5: [["p=5", "x=00", "y=0"], ["p=5", "x=01", "y=0"], ["p=5", "x=a5", "y=1"]],
}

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
             "param_cast_signal_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if "ConversionExpression:parameter-dependent-width" not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: parameter-dependent explicit cast refuses by name")
    tb = """module tb; parameter P=2; logic [7:0] x; wire y;
      param_cast_signal_refuse #(.P(P)) d(.x(x),.y(y));
      initial begin x=8'h00; #1 $display("ROW p=%0d x=00 y=%b",P,y);
        x=8'h01; #1 $display("ROW p=%0d x=01 y=%b",P,y);
        x=8'ha5; #1 $display("ROW p=%0d x=a5 y=%b",P,y); $finish; end
    endmodule
    """
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        for parameter in PARAMS:
            with tempfile.TemporaryDirectory(prefix="sv-param-cast-signal-") as work:
                work = Path(work)
                tb_path = work / "tb.sv"
                tb_path.write_text(tb.replace("parameter P=2", f"parameter P={parameter}"))
                if simulator == "iverilog":
                    exe = work / "sim"
                    run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                         str(SOURCE), str(tb_path)], work)
                    actual = rows(run(["vvp", str(exe)], work))
                else:
                    actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "tb", str(SOURCE), str(tb_path)], work))
            if actual != EXPECTED[parameter]:
                raise RuntimeError(f"{simulator} P={parameter}: {actual}")
        print(f"{'Icarus Verilog 13.0' if simulator == 'iverilog' else 'Xcelium 24.03-s004'}: 12 rows MATCH")

if __name__ == "__main__":
    main()
