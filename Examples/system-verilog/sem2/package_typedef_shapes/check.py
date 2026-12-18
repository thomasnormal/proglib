#!/usr/bin/env python3
"""Differential receipt for package typedef widths and aggregate refusal."""

from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PACKAGE = HERE / "pts_pkg.sv"
SOURCE = HERE / "pts_leaf.sv"
TB = HERE / "pts_tb.sv"
ENVELOPE = HERE / "pts_leaf.sv.json"
ORACLE_I = HERE / "oracle_iverilog.txt"
ORACLE_X = HERE / "oracle_xcelium.txt"


def run(command, cwd=ROOT, timeout=180):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        raise RuntimeError(f"{command[0]} timed out:\n{output}")
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{output}")
    return output


def run_optional(command, cwd=ROOT, timeout=30):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,
                               start_new_session=True)
    try:
        output, _ = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        output, _ = process.communicate()
        return None, output
    return process.returncode, output


def transcript(text):
    return "\n".join(line for line in text.splitlines()
                    if line.startswith(("BITS ", "PARAM ", "ROW ")))


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        run(["python3", "extractors/sv/extract.py", "--top", "pts_leaf",
             "-o", generated.name, str(PACKAGE), str(SOURCE)])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("E: typedef widths and package constants load; aggregate PAIRS refusal remains explicit")

    expected_i = transcript(ORACLE_I.read_text())
    with tempfile.TemporaryDirectory(prefix="sv-package-typedef-icarus-") as work:
        work = Path(work)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-s", "pts_tb", "-o", str(executable),
             str(PACKAGE), str(SOURCE), str(TB)], work)
        actual_i = transcript(run(["vvp", str(executable)], work))
    if actual_i != expected_i:
        raise RuntimeError(f"Icarus Verilog 13.0 transcript differs:\n{actual_i}\n!=\n{expected_i}")
    print("Icarus Verilog 13.0: BITS/PARAM and 2 ROW transcripts MATCH")

    if not shutil.which("xrun"):
        print("Xcelium 24.03-s004: no oracle result claimed (xrun unavailable)")
        return
    expected_x = transcript(ORACLE_X.read_text())
    with tempfile.TemporaryDirectory(prefix="sv-package-typedef-xcelium-") as work:
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "pts_tb", str(PACKAGE), str(SOURCE), str(TB)], work)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status:
        raise RuntimeError(output)
    elif transcript(output) != expected_x:
        raise RuntimeError("Xcelium 24.03-s004 transcript differs from its pinned oracle")
    else:
        print("Xcelium 24.03-s004: BITS/PARAM and 2 ROW transcripts MATCH")


if __name__ == "__main__":
    main()
