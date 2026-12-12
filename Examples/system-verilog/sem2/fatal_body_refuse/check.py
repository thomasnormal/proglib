#!/usr/bin/env python3
"""Receipt for the timed `$fatal` containment."""

import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "fatal_body_refuse.sv"
ENVELOPE = HERE / "fatal_body_refuse.sv.json"


def walk(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from walk(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk(child)


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        result = subprocess.run(
            ["python3", "extractors/sv/extract.py", str(SOURCE)],
            cwd=ROOT, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False)
        if result.returncode:
            raise RuntimeError(result.stdout)
        if ENVELOPE.read_bytes() != Path(str(SOURCE) + ".json").read_bytes():
            raise RuntimeError("envelope is not reproducible")
    envelope = json.loads(ENVELOPE.read_text())
    if not any(node.get("fatal_task") is True for node in walk(envelope)):
        raise RuntimeError("missing fatal_task marker")
    print("extractor: fatal_task marker")

    result = subprocess.run(
        ["/scratch/thomas-ahle/ls-sv4/bin/lean-gate", "lake", "env", "lean",
         "-j", "1", "--run", "harness/sv/conformance/timed_runner.lean",
         str(ENVELOPE), "--fuel", "4096", "--ticks", "2"],
        cwd=ROOT, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, check=False)
    if result.returncode == 0 or "$fatal" not in result.stdout:
        raise RuntimeError(f"timed route did not refuse: {result.stdout}")
    print("timed route: named $fatal refusal")


if __name__ == "__main__":
    main()
