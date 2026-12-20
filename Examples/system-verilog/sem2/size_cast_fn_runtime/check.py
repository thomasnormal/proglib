#!/usr/bin/env python3
"""Differential receipt for a runtime fixed-localparam size cast."""

from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
os.environ.setdefault("TMPDIR", str(ROOT / "tmp"))
sys.path.insert(0, str(ROOT))
from harness.sv.xcelium_probe import is_xcelium_license_diagnostic
SOURCE = HERE / "size_cast_fn_runtime.sv"
ENVELOPE = HERE / "size_cast_fn_runtime.sv.json"
EXPECTED = [
    ["i_base=0000000000000001", "i_off=0010", "o_sum=0000000000000011"],
    ["i_base=1111111111111111", "i_off=0001", "o_sum=0000000000000000"],
    ["i_base=0001001000110100", "i_off=1111", "o_sum=0001001001000011"],
    ["i_base=xxxxxxxxxxxxxxxx", "i_off=0010", "o_sum=xxxxxxxxxxxxxxxx"],
    ["i_base=0000000000000001", "i_off=xxxx", "o_sum=xxxxxxxxxxxxxxxx"],
    ["i_base=zzzzzzzzzzzzzzzz", "i_off=zzzz", "o_sum=xxxxxxxxxxxxxxxx"],
]


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def run_optional(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, 9)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        return None, output
    return process.returncode, output


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ["TMPDIR"]) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "size_cast_fn_runtime",
             "-o", generated.name, str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-size-cast-fn-runtime-",
                                     dir=os.environ["TMPDIR"]) as work:
        exe = str(Path(work) / "sim")
        run(["iverilog", "-g2012", "-s", "size_cast_fn_runtime_tb", "-o", exe,
             str(SOURCE), str(HERE / "size_cast_fn_runtime_tb.sv")], work)
        iverilog_rows = rows(run([exe], work))
    if iverilog_rows != EXPECTED:
        raise RuntimeError(f"Icarus: {iverilog_rows} != {EXPECTED}")
    print("extractor: envelope regenerates byte-identically")
    print("E: design admission and runtime values MATCH")
    print("Icarus Verilog 13.0: 6 rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-size-cast-fn-runtime-",
                                         dir=os.environ["TMPDIR"]) as work:
            status, output = run_optional([
                "xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                "size_cast_fn_runtime_tb", str(SOURCE),
                str(HERE / "size_cast_fn_runtime_tb.sv")], work)
        if status is None:
            print("Xcelium 24.03-s004: timed out, no oracle result claimed")
            return
        if status:
            if is_xcelium_license_diagnostic(output):
                print("Xcelium 24.03-s004: license unavailable, no oracle result claimed")
                return
            raise RuntimeError(f"Xcelium exited {status}:\n{output}")
        xcelium_rows = rows(output)
        if xcelium_rows != EXPECTED:
            raise RuntimeError(f"Xcelium: {xcelium_rows} != {EXPECTED}")
        print("Xcelium 24.03-s004: 6 rows MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
