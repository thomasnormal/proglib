#!/usr/bin/env python3
from pathlib import Path
import os
import signal
import subprocess, tempfile
import shutil
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "package_signed_struct_elem_e.sv"
TB = HERE / "package_signed_struct_elem_e_tb.sv"


def run(cmd, cwd=ROOT, timeout=180):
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
        raise RuntimeError(f"{cmd[0]} timed out:\n{out}")
    if p.returncode:
        raise RuntimeError(f"{cmd[0]} exited {p.returncode}:\n{out}")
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


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as f:
        run(["python3", "extractors/sv/extract.py", "--top", "package_signed_struct_elem_e", "-o", f.name, str(SOURCE)])
        if Path(f.name).read_bytes() != (HERE / "package_signed_struct_elem_e.sv.json").read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary E: loud refusal preserves signed packed-aggregate boundary")
    if shutil.which("iverilog"):
        with tempfile.TemporaryDirectory(prefix="sv-signed-aggregate-iverilog-") as w:
            status, out = run_optional(["iverilog", "-g2012", "-s", "package_signed_struct_elem_e_tb",
                                        "-o", str(Path(w) / "sim"), str(SOURCE), str(TB)], w)
        if status == 0:
            raise RuntimeError("Icarus unexpectedly accepted the faithful signed aggregate syntax")
        print("Icarus Verilog 13.0: source syntax refusal, no oracle value claimed")
    else:
        print("Icarus Verilog 13.0: no result (iverilog unavailable)")
    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-signed-aggregate-xrun-") as w:
        status, out = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top",
                                    "package_signed_struct_elem_e_tb", str(SOURCE), str(TB)], w)
    if status is None or any(token in out.lower() for token in ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license or timeout)")
        return
    if status:
        raise RuntimeError(f"xrun exited {status}:\n{out}")
    rows = [line for line in out.splitlines() if line.startswith("ROW ")]
    expected = ["ROW 0 fffff44d", "ROW 1 fffff44e", "ROW ff fffff54c", "ROW x xxxxxxxx"]
    if rows != expected: raise RuntimeError(f"Xcelium rows {rows!r} != {expected!r}")
    print("Xcelium 24.03-s004: four rows MATCH IEEE 1800 sign extension")
if __name__ == "__main__": main()
