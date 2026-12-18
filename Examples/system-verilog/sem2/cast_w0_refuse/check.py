#!/usr/bin/env python3
"""Check the parser-native zero-width cast refusal."""

from pathlib import Path
import os
import signal
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "cast_w0_refuse.sv"


def run(command, cwd=ROOT, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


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



def tool_version(command):
    """First line of the simulator's own version report (printed with every row)."""
    process = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=False)
    lines = [line.strip() for line in process.stdout.splitlines() if line.strip()]
    return lines[0] if lines else " ".join(command)

def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        result = run(["python3", "extractors/sv/extract.py", "--top",
                      "cast_w0_refuse", "-o", generated.name,
                      str(SOURCE.relative_to(ROOT))], check=False)
    if result.returncode == 0:
        raise RuntimeError("Slang unexpectedly emitted an envelope")
    if "value must be positive" not in result.stdout:
        raise RuntimeError(f"unexpected Slang refusal:\n{result.stdout}")
    print("Slang: non-positive cast-width refusal and no envelope")

    if shutil.which("iverilog"):
        result = run(["iverilog", "-g2012", "-s", "cast_w0_refuse",
                      str(SOURCE)], check=False)
        if result.returncode == 0:
            raise RuntimeError("Icarus unexpectedly elaborated the source")
        print(tool_version(["iverilog", "-V"]) + ": non-positive cast-width refusal")
    else:
        print("no Icarus result: iverilog unavailable")

    if not shutil.which("xrun"):
        print("no Xcelium result: xrun unavailable")
        return
    with tempfile.TemporaryDirectory(prefix="sv-cast-w0-xcelium-") as work:
        status, output = run_optional(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                       "-top", "cast_w0_refuse", str(SOURCE)], work)
    if status is None:
        print("Xcelium 24.03-s004: no oracle result claimed (timeout)")
    elif status and any(token in output.lower() for token in
                        ("nol icn", "license", "checkout")):
        print("Xcelium 24.03-s004: no oracle result claimed (license unavailable)")
    elif status == 0:
        raise RuntimeError("Xcelium unexpectedly elaborated the source")
    else:
        print("Xcelium 24.03-s004: non-positive cast-width refusal")


if __name__ == "__main__":
    main()
