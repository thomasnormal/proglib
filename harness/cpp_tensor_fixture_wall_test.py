#!/usr/bin/env python3
"""Pin the current boundary for the tensor-shaped C++ fixture."""

from pathlib import Path
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path("/var/tmp/thomas-ahle/fleet2/audits/model-rtl-packets/02-container-record-path/tensor3.cpp")


def count_kind(value, kind):
    if isinstance(value, dict):
        return (value.get("kind") == kind) + sum(count_kind(item, kind)
                                                  for item in value.values())
    if isinstance(value, list):
        return sum(count_kind(item, kind) for item in value)
    return 0


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-tensor-wall-") as directory:
        work = Path(directory)
        source = work / SOURCE.name
        source.write_bytes(SOURCE.read_bytes())
        native = subprocess.run([clang, "--no-default-config", "-std=c++23",
                                 "-O0", "-fsyntax-only", str(source)],
                                cwd=ROOT, capture_output=True, text=True,
                                timeout=120)
        if native.returncode:
            raise SystemExit("tensor fixture native syntax check failed\n" + native.stderr)
        envelope = work / "tensor3.json"
        result = subprocess.run(
            ["python3", str(ROOT / "extractors/c/extract.py"), "--lang", "c++",
             "--std", "c++23", str(source), "-o", str(envelope)],
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise SystemExit("tensor fixture extraction changed\n" + result.stderr)
        document = json.loads(envelope.read_text(encoding="utf-8"))
        if len(document.get("structured_types", [])) != 16:
            raise SystemExit("tensor fixture structured-type count changed")
        if len(document.get("structured_expr_types", [])) != 310:
            raise SystemExit("tensor fixture expression-evidence count changed")
        if count_kind(document, "Unsupported") != 3:
            raise SystemExit("tensor fixture unsupported-node count changed")
    print("C++ tensor fixture wall: extraction succeeds with 16 structured types, 310 expression rows, 3 unsupported nodes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
