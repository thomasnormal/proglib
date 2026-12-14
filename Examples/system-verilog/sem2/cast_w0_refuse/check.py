#!/usr/bin/env python3
"""Check the parser-native zero-width cast refusal."""

from pathlib import Path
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

    if shutil.which("xrun"):
        result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "cast_w0_refuse", str(SOURCE)], check=False)
        if result.returncode == 0:
            raise RuntimeError("Xcelium unexpectedly elaborated the source")
        print(tool_version(["xrun", "-version"]) + ": non-positive cast-width refusal")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
