#!/usr/bin/env python3
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def run(cmd, cwd=ROOT):
    p = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=120)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-pkg-fn-loop-") as w:
        exe = str(Path(w) / "sim")
        run(["iverilog", "-g2012", "-s", "pkg_fn_loop_param_tb", "-o", exe,
             str(HERE / "pkg_fn_loop_param.sv"), str(HERE / "pkg_fn_loop_param_tb.sv")], w)
        out = run([exe], w)
        if "ROW q=00" not in out:
            raise RuntimeError(out)
    print("Icarus Verilog 13.0: 1 row MATCH")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-xcelium-pkg-fn-loop-") as w:
            out = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                       "pkg_fn_loop_param_tb", str(HERE / "pkg_fn_loop_param.sv"),
                       str(HERE / "pkg_fn_loop_param_tb.sv")], w)
        if "ROW q=00" not in out:
            raise RuntimeError(out)
        print("Xcelium 24.03-s004: 1 row MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
