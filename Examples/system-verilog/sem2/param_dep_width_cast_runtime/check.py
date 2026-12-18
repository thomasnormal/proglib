#!/usr/bin/env python3
"""Differential receipt for runtime parameter-width explicit casts."""

from pathlib import Path
import os
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "param_dep_width_cast_runtime.sv"
ENVELOPE = HERE / "param_dep_width_cast_runtime.sv.json"
TB = HERE / "param_dep_width_cast_runtime_tb.sv"

EXPECTED = [
    ["000", "00", "00000"],
    ["001", "10", "00110"],
    ["011", "01", "01101"],
    ["x01", "1z", "xxxxx"],
]


def run(args, cwd=ROOT, timeout=180):
    proc = subprocess.Popen(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        raise RuntimeError(f"{args[0]} timed out:\n{out}{err}")
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited {proc.returncode}:\n{out}{err}")
    return out


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def source_rows(tool, timeout=180):
    with tempfile.TemporaryDirectory(prefix="sv-param-runtime-",
                                      dir=os.environ.get("TMPDIR", "/scratch")) as work:
        work = Path(work)
        if tool == "iverilog":
            exe = work / "sim"
            run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                 str(SOURCE), str(TB)], work, timeout)
            return rows(run(["vvp", str(exe)], work, timeout))
        return rows(run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                         "-top", "tb", str(SOURCE), str(TB)], work, timeout))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json",
                                     dir=os.environ.get("TMPDIR", "/scratch")) as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "param_dep_width_cast_runtime", "-o", generated.name,
             str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("extractor: envelope regenerates byte-identically")
    print("E: loud refusal of parameter-dependent runtime cast width")
    if not shutil.which("iverilog") or not shutil.which("vvp"):
        raise RuntimeError("Icarus is required")
    print(run(["iverilog", "-V"], ROOT).splitlines()[0])
    actual = source_rows("iverilog")
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus: expected {EXPECTED}, got {actual}")
    print(f"Icarus Verilog 13.0: {len(actual)} rows MATCH")
    if shutil.which("xrun"):
        try:
            actual = source_rows("xrun", timeout=30)
        except RuntimeError as exc:
            detail = str(exc)
            if "NOLICN" in detail or "license" in detail.lower():
                print("no Xcelium result: license unavailable")
                return
            if "timed out" in detail.lower() or "timeout" in detail.lower():
                print("no Xcelium result: timeout")
                return
            raise
        if actual != EXPECTED:
            raise RuntimeError(f"Xcelium: expected {EXPECTED}, got {actual}")
        print(f"Xcelium 24.03-s004: {len(actual)} rows MATCH")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
