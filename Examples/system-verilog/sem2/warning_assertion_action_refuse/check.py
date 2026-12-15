#!/usr/bin/env python3
"""Clean-room check for the executable immediate-assertion warning boundary."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
SOURCE = HERE / "warning_assertion_action_refuse.sv"
ENVELOPE = HERE / "warning_assertion_action_refuse.sv.json"


def main():
    scratch = ROOT / "tmp"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as work:
        out = Path(work) / ENVELOPE.name
        subprocess.run([sys.executable, str(ROOT / "extractors/sv/extract.py"),
                        str(SOURCE), "--top", "warning_assertion_action_refuse",
                        "-o", str(out)], check=True)
        if out.read_bytes() != ENVELOPE.read_bytes():
            raise SystemExit("envelope is stale")
    payload = json.loads(ENVELOPE.read_text())
    refusals = []
    internal = []
    def walk(node):
        if isinstance(node, dict):
            if node.get("kind") == "Unsupported":
                refusals.append(node.get("sv_kind"))
                if str(node.get("sv_kind", "")).startswith("ExtractorInternal:"):
                    internal.append(node.get("sv_kind"))
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)
    walk(payload)
    if refusals != ["ImmediateAssertion:warning-action"]:
        raise SystemExit(f"unexpected refusals: {refusals}")
    if internal:
        raise SystemExit(f"internal refusals: {internal}")
    iverilog = shutil.which("iverilog")
    if iverilog:
        with tempfile.TemporaryDirectory(dir=ROOT / "tmp") as work:
            binary = Path(work) / "a.out"
            subprocess.run([iverilog, "-g2012", "-o", str(binary), str(SOURCE)], check=True)
            result = subprocess.run(["vvp", str(binary)], check=True,
                                    capture_output=True, text=True)
            if "WARN" not in result.stderr and "WARN" not in result.stdout:
                raise SystemExit("Icarus did not emit WARN")
            if "PASS" not in result.stdout:
                raise SystemExit("Icarus did not emit PASS")
            print("Icarus oracle: WARN and PASS observed")
    else:
        print("Icarus unavailable: no oracle result is claimed")
if __name__ == "__main__":
    main()
