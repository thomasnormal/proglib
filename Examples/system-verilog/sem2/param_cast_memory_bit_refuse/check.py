#!/usr/bin/env python3
"""Receipt for parameter-dependent casts around memory bit-selects."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_cast_memory_bit_refuse.sv"
ENVELOPE = HERE / "param_cast_memory_bit_refuse.sv.json"
PARAMS = (1, 2, 4, 5)
EXPECTED = {
    p: [[f"p={p}", f"i={i}", f"y={1 if i == 0 else 0}"]
        for i in range(4)]
    for p in PARAMS
}


def run(command, cwd=ROOT, env=None, check=True):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "param_cast_memory_bit_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary",
                  str(ENVELOPE)])
    if "ConversionExpression:parameter-dependent-width" not in census:
        raise RuntimeError(census)
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: parameter-dependent memory bit-select cast refuses by name")
    tb = """module tb; parameter P=2; logic [1:0] i; wire y;
      param_cast_memory_bit_refuse #(.P(P)) d(.i(i),.y(y));
      initial begin
        i=0; #1 $display("ROW p=%0d i=0 y=%b",P,y);
        i=1; #1 $display("ROW p=%0d i=1 y=%b",P,y);
        i=2; #1 $display("ROW p=%0d i=2 y=%b",P,y);
        i=3; #1 $display("ROW p=%0d i=3 y=%b",P,y); $finish;
      end
    endmodule
    """
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        for parameter in PARAMS:
            with tempfile.TemporaryDirectory(prefix="sv-param-cast-memory-") as work:
                work = Path(work)
                tb_path = work / "tb.sv"
                tb_path.write_text(tb.replace("parameter P=2",
                                              f"parameter P={parameter}"))
                if simulator == "iverilog":
                    exe = work / "sim"
                    run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                         str(SOURCE), str(tb_path)], work)
                    actual = rows(run(["vvp", str(exe)], work))
                else:
                    actual = rows(run(["xrun", "-sv", "-q", "-timescale",
                                       "1ns/1ps", "-top", "tb", str(SOURCE),
                                       str(tb_path)], work))
            if actual != EXPECTED[parameter]:
                raise RuntimeError(f"{simulator} P={parameter}: {actual}")
        label = "Icarus Verilog 13.0" if simulator == "iverilog" else "Xcelium 24.03-s004"
        print(f"{label}: 16 rows MATCH")


if __name__ == "__main__":
    main()
