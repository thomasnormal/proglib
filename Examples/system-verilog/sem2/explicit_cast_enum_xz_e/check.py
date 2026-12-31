#!/usr/bin/env python3
"""Receipt for x/z-valued enum members at the explicit-cast boundary."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "explicit_cast_enum_xz_e.sv"
ENVELOPE = HERE / "explicit_cast_enum_xz_e.sv.json"
TB = HERE / "explicit_cast_enum_xz_e_tb.sv"
EXPECTED = [["0", "1", "1"], ["f", "0", "0"]]


def run(args, cwd=ROOT):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def rows(output):
    return [[field.split("=", 1)[1] for field in line.split()[1:]]
            for line in output.splitlines() if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ.get("TMPDIR")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "explicit_cast_enum_xz_e",
             "-o", generated.name, str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    census = run(["python3", "harness/sv/refusal_census.py", "ordinary", str(ENVELOPE)])
    refusal = "unsupported node 'ConversionExpression:Explicit' in a constant context"
    if refusal not in census:
        raise RuntimeError(f"missing explicit-cast refusal: {census}")
    print("extractor: x/z enum arithmetic remains ConversionExpression:Explicit refusal")
    with tempfile.TemporaryDirectory(prefix="sv-enum-xz-", dir=os.environ.get("TMPDIR")) as work:
        executable = Path(work) / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(SOURCE), str(TB)], Path(work))
        actual = rows(run(["vvp", str(executable)], Path(work)))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print("Icarus Verilog 13.0: 2 source rows MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-enum-xz-xrun-", dir=os.environ.get("TMPDIR")) as work:
            actual = rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                               str(SOURCE), str(TB)], Path(work)))
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print("Xcelium: 2 source rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
