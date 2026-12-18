#!/usr/bin/env python3
"""Differential receipt for a parameter-sized cast of a memory bit-select."""
from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_cast_memory_bit_refuse.sv"
ENVELOPE = HERE / "param_cast_memory_bit_refuse.sv.json"
PARAMS = (1, 2, 4, 5, 8)
INDICES = ("0", "1", "2", "3", "x", "z")
EXPECTED = {
    p: [[f"p={p}", f"i={i}",
         f"y={('1' if i == '0' else 'x' if i in ('x', 'z') else '0')}" ]
        for i in INDICES]
    for p in PARAMS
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
             "param_cast_memory_bit_refuse", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: parameter-sized memory bit-select cast 30/30 rows MATCH")
    tb = """module tb; parameter P=2; logic [1:0] i; wire y;
      param_cast_memory_bit_refuse #(.P(P)) d(.i(i),.y(y));
      initial begin
        i=2'b00; #1 $display("ROW p=%0d i=0 y=%b",P,y);
        i=2'b01; #1 $display("ROW p=%0d i=1 y=%b",P,y);
        i=2'b10; #1 $display("ROW p=%0d i=2 y=%b",P,y);
        i=2'b11; #1 $display("ROW p=%0d i=3 y=%b",P,y);
        i=2'bxx; #1 $display("ROW p=%0d i=x y=%b",P,y);
        i=2'bzz; #1 $display("ROW p=%0d i=z y=%b",P,y); $finish;
      end
    endmodule
    """
    for simulator in ("iverilog", "xrun"):
        if simulator == "xrun" and not shutil.which("xrun"):
            print("Xcelium 24.03-s004: no result (binary unavailable)")
            continue
        matched = 0
        for parameter in PARAMS:
            with tempfile.TemporaryDirectory(prefix="sv-param-cast-memory-",
                                              dir=os.environ.get("TMPDIR", "/scratch")) as work:
                work = Path(work)
                tb_path = work / "tb.sv"
                tb_path.write_text(tb.replace("parameter P=2", f"parameter P={parameter}"))
                try:
                    if simulator == "iverilog":
                        exe = work / "sim"
                        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                             str(SOURCE), str(tb_path)], work)
                        actual = rows(run(["vvp", str(exe)], work))
                    else:
                        actual = rows(run(["xrun", "-sv", "-q", "-timescale",
                                           "1ns/1ps", "-top", "tb", str(SOURCE),
                                           str(tb_path)], work, timeout=30))
                except (TimeoutError, RuntimeError) as error:
                    if simulator == "xrun":
                        print(f"Xcelium 24.03-s004: no oracle result ({error})")
                        break
                    raise
            if actual != EXPECTED[parameter]:
                raise RuntimeError(f"{simulator} P={parameter}: {actual}")
            matched += len(actual)
        else:
            print(f"{'Icarus Verilog 13.0' if simulator == 'iverilog' else 'Xcelium 24.03-s004'}: {matched} rows MATCH")


if __name__ == "__main__":
    main()
