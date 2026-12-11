#!/usr/bin/env python3
"""Pin native agreement and explicit refusal boundaries for C++ float builtins."""

from pathlib import Path
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "harness" / "cpp_proof_surface" / "float_rounding_contract.cpp"


def count_kind(value, kind):
    if isinstance(value, dict):
        return (value.get("kind") == kind) + sum(count_kind(item, kind)
                                                  for item in value.values())
    if isinstance(value, list):
        return sum(count_kind(item, kind) for item in value)
    return 0


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-float-contract-wall-") as directory:
        work = Path(directory)
        native_returns = []
        for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
            binary = work / suffix
            flags = [clang, "--no-default-config", "-std=c++23", option,
                     "-fno-strict-aliasing"]
            if suffix == "san":
                flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
            compiled = subprocess.run(flags + [str(SOURCE), "-o", str(binary)],
                                      cwd=ROOT, capture_output=True, text=True,
                                      timeout=120)
            if compiled.returncode:
                raise SystemExit("native compile failed\n" + compiled.stderr)
            native = subprocess.run([str(binary)], cwd=ROOT, capture_output=True,
                                    text=True, timeout=30)
            native_returns.append(native.returncode)
        if native_returns != [0, 0, 0]:
            raise SystemExit("native O0/O2/ASan+UBSan disagreement")
        envelope = work / "float.json"
        result = subprocess.run(
            ["python3", str(ROOT / "extractors/c/extract.py"), "--lang", "c++",
             "--std", "c++23", str(SOURCE), "-o", str(envelope)],
            cwd=ROOT, capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise SystemExit("float extraction changed\n" + result.stderr)
        document = json.loads(envelope.read_text(encoding="utf-8"))
        if count_kind(document, "Unsupported") != 2:
            raise SystemExit("expected two explicit unsupported builtin observations")
    print("C++ float contract wall: native O0/O2/ASan+UBSan agree and 2 builtins remain explicit Unsupported")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
