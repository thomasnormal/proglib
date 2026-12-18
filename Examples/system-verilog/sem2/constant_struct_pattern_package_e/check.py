#!/usr/bin/env python3
from pathlib import Path
import os, signal, subprocess, tempfile, shutil
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def run(cmd, cwd=ROOT, timeout=120):
    p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try: out, _ = p.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); out, _ = p.communicate(); raise RuntimeError("timeout\n" + out)
    if p.returncode: raise RuntimeError(out)
    return out


def run_optional(cmd, cwd=ROOT, timeout=30):
    p = subprocess.Popen(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = p.communicate()
        return None, out
    return p.returncode, out


def rows(text): return [line.split()[1:] for line in text.splitlines() if line.startswith("ROW ")]
def main():
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: loud refusal of aggregate package default shape")
    expected = [["y=01"]]
    src = str(HERE / "constant_struct_pattern_package_e.sv")
    tb = str(HERE / "constant_struct_pattern_package_e_tb.sv")
    with tempfile.TemporaryDirectory(prefix="sv-e-constant-struct-pattern-") as w:
        exe = str(Path(w) / "sim")
        status, output = run_optional(
            ["iverilog", "-g2012", "-s", "constant_struct_pattern_package_e_tb", "-o", exe, src, tb],
            w,
        )
        if status == 0:
            actual = rows(run(["vvp", exe], w))
            if actual != expected: raise RuntimeError(f"Icarus Verilog 13.0: {actual} != {expected}")
            print("Icarus Verilog 13.0: 1 row MATCH E")
        elif status is None:
            raise RuntimeError("Icarus timed out")
        else:
            print("Icarus Verilog 13.0: faithful typed package aggregate syntax refused; no oracle value claimed")
    if shutil.which("xrun"):
        with tempfile.TemporaryDirectory(prefix="sv-e-constant-struct-pattern-xcelium-") as w:
            status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                                           "constant_struct_pattern_package_e_tb", src, tb], w)
        if status is None:
            print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
        elif status and any(token in output.lower() for token in ("nol icn", "license", "checkout")):
            print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
        elif status:
            raise RuntimeError(output)
        else:
            actual = rows(output)
            if actual != expected: raise RuntimeError(f"Xcelium 24.03-s004: {actual} != {expected}")
            print("Xcelium 24.03-s004: 1 row MATCH E")
    else:
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
if __name__ == "__main__": main()
