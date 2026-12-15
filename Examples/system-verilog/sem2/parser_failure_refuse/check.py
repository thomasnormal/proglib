#!/usr/bin/env python3
"""Check the parser-native undeclared-signal refusal."""

from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "parser_failure_refuse.sv"


def run(args, cwd=ROOT, check=True):
    result = subprocess.run(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as envelope:
        result = run(["python3", "extractors/sv/extract.py", "--top",
                      "parser_failure_refuse", "-o", envelope.name,
                      str(SOURCE.relative_to(ROOT))], check=False)
    if result.returncode == 0:
        raise RuntimeError("Slang unexpectedly emitted an envelope")
    if "use of undeclared identifier 'missing_signal'" not in result.stdout:
        raise RuntimeError(f"unexpected Slang refusal:\n{result.stdout}")
    print("Slang: undeclared-identifier refusal and no envelope")

    if shutil.which("iverilog"):
        result = run(["iverilog", "-g2012", "-s", "parser_failure_refuse",
                      str(SOURCE)], check=False)
        if result.returncode == 0:
            raise RuntimeError("Icarus unexpectedly elaborated the source")
        print("Icarus Verilog 13.0: elaboration refusal")
    else:
        print("no Icarus result: iverilog unavailable")

    if shutil.which("xrun"):
        result = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "parser_failure_refuse", str(SOURCE)],
                     check=False)
        if result.returncode == 0:
            raise RuntimeError("Xcelium unexpectedly elaborated the source")
        print("Xcelium 24.03-s004: elaboration refusal")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
