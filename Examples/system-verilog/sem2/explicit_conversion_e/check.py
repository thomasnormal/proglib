#!/usr/bin/env python3
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
os.environ.setdefault("TMPDIR", str(ROOT / "tmp"))
SOURCE = HERE / "explicit_conversion_e.sv"
ENVELOPE = HERE / "explicit_conversion_e.sv.json"
EXPECTED = [
    ["a=00000000", "y=00001000"],
    ["a=00000001", "y=00001001"],
    ["a=11111000", "y=00000000"],
    ["a=xxxxxxxx", "y=xxxxxxxx"],
]


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def rows(output):
    return [line.split()[1:] for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ["TMPDIR"]) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "explicit_conversion_e",
             "--retain-proc-rewrites", "--retain-loops", "-o", generated.name,
             str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-explicit-conversion-", dir=os.environ["TMPDIR"]) as w:
        exe = str(Path(w) / "sim")
        run(["iverilog", "-g2012", "-s", "explicit_conversion_e_tb", "-o", exe,
             str(SOURCE), str(HERE / "explicit_conversion_e_tb.sv")], w)
        iverilog_rows = rows(run([exe], w))
    if iverilog_rows != EXPECTED:
        raise RuntimeError(f"Icarus: {iverilog_rows} != {EXPECTED}")
    print("extractor: envelope regenerates byte-identically")
    print("Icarus Verilog 13.0: 4 rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-explicit-conversion-", dir=os.environ["TMPDIR"]) as w:
            xcelium_rows = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                                     "explicit_conversion_e_tb", str(SOURCE),
                                     str(HERE / "explicit_conversion_e_tb.sv")], w))
        if xcelium_rows != EXPECTED:
            raise RuntimeError(f"Xcelium: {xcelium_rows} != {EXPECTED}")
        print("Xcelium 24.03-s004: 4 rows MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
