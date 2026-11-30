#!/usr/bin/env python3
"""Source-derived C++23 namespace execution row for the shared front door."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"


def main():
    source = "namespace n { int f(int x){ return x+1; } } int main(){ return n::f(2)==3?0:1; }"
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-namespace-") as directory:
        work = Path(directory)
        path = work / "namespace.cpp"
        path.write_text(source, encoding="utf-8")
        native = []
        for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
            binary = work / suffix
            flags = [clang, "--no-default-config", "-std=c++23", option,
                     "-fno-strict-aliasing"]
            if suffix == "san":
                flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
            compiled = subprocess.run(flags + [str(path), "-o", str(binary)],
                                      capture_output=True, text=True, timeout=90)
            if compiled.returncode:
                raise SystemExit("native compile failed\n" + compiled.stderr)
            native.append(subprocess.run([str(binary)], capture_output=True,
                                         text=True, timeout=30))
        result = subprocess.run(
            [str(LEANC), "--lang", "c++", str(path), "--cache", str(work / "cache"),
             "--fuel", "4096", "--compare", "--json"],
            cwd=str(ROOT), capture_output=True, text=True, timeout=120)
        if result.returncode != 0 or any(run.returncode != 0 for run in native):
            raise SystemExit("namespace model/native disagreement\n" +
                             result.stdout + result.stderr)
    print("C++ namespace row: 1/1 source-derived MATCH, O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
