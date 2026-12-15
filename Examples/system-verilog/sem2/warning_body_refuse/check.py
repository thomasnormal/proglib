#!/usr/bin/env python3
"""Receipt for the parser-side $warning containment."""

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "warning_body_refuse.sv"
ENVELOPE = HERE / "warning_body_refuse.sv.json"


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    run(["python3", "extractors/sv/extract.py", str(SOURCE)])
    envelope = json.loads(ENVELOPE.read_text())
    refusals = []

    def walk(value):
        if isinstance(value, dict):
            if value.get("kind") == "Unsupported":
                refusals.append(value.get("sv_kind"))
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    walk(envelope)
    if "SysCall:$warning" not in refusals:
        raise RuntimeError(f"missing warning refusal: {refusals}")
    if any(value and value.startswith("ExtractorInternal:") for value in refusals):
        raise RuntimeError(f"internal refusal leaked: {refusals}")
    print("extractor: SysCall:$warning")

    iverilog = shutil.which("iverilog")
    if iverilog is None:
        raise RuntimeError("iverilog is unavailable")
    with tempfile.TemporaryDirectory(prefix="sv-warning-body-") as work:
        work = Path(work)
        exe = work / "sim"
        run([iverilog, "-g2012", "-o", str(exe), str(SOURCE)], cwd=work)
        output = run(["vvp", str(exe)], cwd=work)
    if "PASS" not in output or "WARNING:" not in output:
        raise RuntimeError(f"Icarus diagnostic/output mismatch: {output}")
    print("Icarus Verilog 13.0: warning plus PASS")

    xrun_name = os.environ.get("SV_ORACLE")
    xrun = Path(xrun_name) if xrun_name else None
    if xrun is None or not xrun.exists():
        print("Xcelium 26.09-s001: no result (wrapper unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="sv-warning-body-xcelium-") as work:
        output = run([str(xrun), str(SOURCE)], cwd=work)
    if "PASS" not in output or "WARN" not in output:
        raise RuntimeError(f"Xcelium diagnostic/output mismatch: {output}")
    print("Xcelium 26.09-s001: warning plus PASS")


if __name__ == "__main__":
    main()
