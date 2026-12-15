#!/usr/bin/env python3
"""Receipt for the automatic-function procedural-call refusal."""

import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "automatic_function_call_refuse.sv"
ENVELOPE = HERE / "automatic_function_call_refuse.sv.json"


def run(command, cwd=ROOT, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def main():
    run(["python3", "extractors/sv/extract.py", str(SOURCE)])
    if ENVELOPE.read_bytes() != Path(str(SOURCE) + ".json").read_bytes():
        raise RuntimeError("envelope is not reproducible")
    envelope = json.loads(ENVELOPE.read_text())
    refusals = [node.get("sv_kind") for node in walk(envelope)
                if node.get("kind") == "Unsupported"]
    if "SubroutineSymbol:Subroutine" not in refusals:
        raise RuntimeError(f"missing function refusal: {refusals}")
    if "CallExpression" not in refusals:
        raise RuntimeError(f"missing call refusal: {refusals}")
    if any(value and value.startswith("ExtractorInternal:") for value in refusals):
        raise RuntimeError(f"internal refusal leaked: {refusals}")
    print("extractor: SubroutineSymbol:Subroutine and CallExpression")

    iverilog = shutil.which("iverilog") or "iverilog"
    version_output = run([iverilog, "-V"])
    version_line = next(
        (line.strip() for line in version_output.splitlines()
         if "Icarus Verilog" in line),
        "Icarus Verilog",
    )
    with tempfile.TemporaryDirectory(prefix="sv-automatic-function-") as work:
        work = Path(work)
        exe = work / "sim"
        run([iverilog, "-g2012", "-o", str(exe), str(SOURCE)], cwd=work)
        output = run(["vvp", str(exe)], cwd=work)
    rows = [line for line in output.splitlines() if line.startswith("R=")]
    if rows != ["R=101z100x"]:
        raise RuntimeError(f"Icarus row mismatch: {rows}")
    print(f"{version_line}: R=101z100x")

    xrun_name = os.environ.get("SV_ORACLE", "")
    xrun = Path(xrun_name) if xrun_name else None
    if xrun is None or not xrun.exists():
        print("Xcelium 26.09-s001: no result (wrapper unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-automatic-function-xcelium-") as work:
        output = run([str(xrun), str(SOURCE)], cwd=work)
    rows = [line for line in output.splitlines() if line.startswith("R=")]
    if rows != ["R=101z100x"]:
        raise RuntimeError(f"Xcelium row mismatch: {rows}")
    version = next(
        (match.group(1) for line in output.splitlines()
         if (match := re.search(r"xrun\(64\).*?(\d+\.\d+-s\d+)", line))),
        "unknown-version",
    )
    print(f"Xcelium {version}: R=101z100x")


if __name__ == "__main__":
    main()
