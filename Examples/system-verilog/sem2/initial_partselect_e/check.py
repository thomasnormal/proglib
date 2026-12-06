#!/usr/bin/env python3
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
os.environ.setdefault("TMPDIR", str(ROOT / "tmp"))
SOURCE = HERE / "initial_partselect_e.sv"
ENVELOPE = HERE / "initial_partselect_e.sv.json"
EXPECTED = "ROW a=xxxxxxxx y=xxxx"


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def main():
    with tempfile.NamedTemporaryFile(suffix=".json", dir=os.environ["TMPDIR"]) as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "initial_partselect_e",
             "--retain-proc-rewrites", "--retain-loops", "-o", generated.name,
             str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-initial-partselect-", dir=os.environ["TMPDIR"]) as w:
        exe = str(Path(w) / "sim")
        run(["iverilog", "-g2012", "-s", "initial_partselect_e_tb", "-o", exe,
             str(SOURCE), str(HERE / "initial_partselect_e_tb.sv")], w)
        out = run([exe], w)
    if EXPECTED not in out:
        raise RuntimeError(out)
    print("extractor: envelope regenerates byte-identically")
    print("Icarus Verilog 13.0: 1 row MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-initial-partselect-", dir=os.environ["TMPDIR"]) as w:
            out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                       "initial_partselect_e_tb", str(SOURCE),
                       str(HERE / "initial_partselect_e_tb.sv")], w)
        if EXPECTED not in out:
            raise RuntimeError(out)
        print("Xcelium 24.03-s004: 1 row MATCH")
    else:
        print("Xcelium 24.03-s004: no result (binary unavailable)")


if __name__ == "__main__":
    main()
