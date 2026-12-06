#!/usr/bin/env python3
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
os.environ.setdefault("TMPDIR", str(ROOT / "tmp"))


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=120)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-module-fn-decl-", dir=os.environ["TMPDIR"]) as w:
        exe = str(Path(w) / "sim")
        run(["iverilog", "-g2012", "-s", "module_const_fn_decl_tb", "-o", exe,
             str(HERE / "module_const_fn_decl.sv"), str(HERE / "module_const_fn_decl_tb.sv")], w)
        out = run([exe], w)
        if "ROW y=8" not in out:
            raise RuntimeError(out)
    print("Icarus Verilog 13.0: 1 row MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-module-fn-decl-", dir=os.environ["TMPDIR"]) as w:
            out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                       "module_const_fn_decl_tb", str(HERE / "module_const_fn_decl.sv"),
                       str(HERE / "module_const_fn_decl_tb.sv")], w)
        if "ROW y=8" not in out:
            raise RuntimeError(out)
        print("Xcelium 24.03-s004: 1 row MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
