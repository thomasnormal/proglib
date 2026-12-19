#!/usr/bin/env python3
"""Primitive initial-input wrong-value containment receipt."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "primitive_initial_input_refuse.sv"
ENVELOPE = HERE / "primitive_initial_input_refuse.sv.json"

def main():
    with tempfile.TemporaryDirectory(dir=ROOT / "tmp") as work:
        out = Path(work) / ENVELOPE.name
        subprocess.run(["python3", str(ROOT / "extractors/sv/extract.py"),
                        str(SOURCE), "--top", "primitive_initial_input_refuse",
                        "-o", str(out)], check=True)
        if out.read_bytes() != ENVELOPE.read_bytes():
            raise SystemExit("envelope is stale")
    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(dir=ROOT / "tmp") as work:
            binary = Path(work) / "a.out"
            subprocess.run(["iverilog", "-g2012", "-o", str(binary), str(SOURCE)], check=True)
            result = subprocess.run(["vvp", str(binary)], check=True,
                                    capture_output=True, text=True)
            if "ROW y=0" not in result.stdout:
                raise SystemExit(f"unexpected Icarus output: {result.stdout}")
            print("Icarus oracle: ROW y=0")
    else:
        print("Icarus unavailable: no oracle result is claimed")
    print("extractor: envelope regenerates byte-identically")

if __name__ == "__main__":
    main()
