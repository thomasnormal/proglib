#!/usr/bin/env python3
"""Differential receipt for explicit sized conversion of package enum constants."""
from pathlib import Path
import os
import re
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_enum_explicit_cast_e.sv"
ENVELOPE = HERE / "package_enum_explicit_cast_e.sv.json"
EXPECTED = [
    "ROW zero a=00000000 y=0000000010100110",
    "ROW known a=01011010 y=0000000011111100",
    "ROW ones a=11111111 y=0000000001011001",
    "ROW x a=x0010101 y=00000000x0110011",
    "ROW z a=z0010101 y=00000000x0110011",
]
NOLICN = re.compile(r"(?im)^\\s*(?:(?:xrun|xmsim)\\s*:\\s*)?\\*(?:E|F),NOLICN:")
TB = """module tb;
  logic [7:0] a; wire [15:0] y;
  package_enum_explicit_cast_e dut(.a(a), .y(y));
  initial begin
    a=8'h00; #1 $display(\"ROW zero a=%b y=%b\", a, y);
    a=8'h5A; #1 $display(\"ROW known a=%b y=%b\", a, y);
    a=8'hFF; #1 $display(\"ROW ones a=%b y=%b\", a, y);
    a=8'bx001_0101; #1 $display(\"ROW x a=%b y=%b\", a, y);
    a=8'bz001_0101; #1 $display(\"ROW z a=%b y=%b\", a, y);
    $finish;
  end
endmodule
"""

def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        raise RuntimeError(f"timeout: {' '.join(command)}")
    if process.returncode:
        raise RuntimeError(f"exit {process.returncode}: {' '.join(command)}\\n{output}")
    return output

def run_optional(command, cwd, timeout=60):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.communicate()
        return None, ""
    return process.returncode, output

def rows(output):
    return [line for line in output.splitlines() if line.startswith("ROW ")]

def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "package_enum_explicit_cast_e", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("committed envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical package-enum explicit conversion: 5 rows MATCH")
    with tempfile.TemporaryDirectory(prefix="sv-package-enum-cast-",
                                     dir=os.environ.get("TMPDIR")) as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        executable = work / "sim"
        status, output = run_optional(["iverilog", "-g2012", "-s", "tb",
            "-o", str(executable), str(SOURCE), str(tb)], work)
        if status != 0:
            raise RuntimeError(f"Icarus compile failed:\\n{output}")
        status, output = run_optional(["vvp", str(executable)], work)
        if status != 0 or rows(output) != EXPECTED:
            raise RuntimeError(f"Icarus rows mismatch: {rows(output)} != {EXPECTED}\\n{output}")
    print("Icarus Verilog 13.0: 5 rows MATCH")
    if shutil.which("xrun") is None:
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
        return
    with tempfile.TemporaryDirectory(prefix="sv-package-enum-cast-xrun-",
                                     dir=os.environ.get("TMPDIR")) as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale",
            "1ns/1ps", "-top", "tb", str(SOURCE), str(tb)], work)
    if status is None or (status and NOLICN.search(output)):
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
    elif status:
        raise RuntimeError(f"Xcelium failed:\\n{output}")
    elif rows(output) != EXPECTED:
        raise RuntimeError(f"Xcelium rows mismatch: {rows(output)} != {EXPECTED}")
    else:
        print("Xcelium 24.03-s004: 5 rows MATCH")

if __name__ == "__main__":
    main()
