#!/usr/bin/env python3
"""Source-derived C++23 bool and scoped-enum rows on the shared front door."""

from __future__ import print_function

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"
RUNNER = ROOT / ".lake" / "build" / "bin" / "c-torture-run"
CASES = [
    ("bool-object", "int main(){ bool ok = true; return ok ? 0 : 1; }", 0),
    ("enum-class-object", "enum class Color : unsigned char { red=1, blue=2 }; int main(){ Color c = Color::blue; return c == Color::blue ? 0 : 1; }", 0),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def value(result):
    match = re.search(r"(?m)^ok\t(-?\d+)$", result.stdout)
    return int(match.group(1)) if match else None


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-bool-enum-") as directory:
        work = Path(directory)
        for i, (name, source, expected) in enumerate(CASES):
            path, envelope = work / (str(i) + ".cpp"), work / (str(i) + ".json")
            path.write_text(source, encoding="utf-8")
            binaries = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                binaries.append(run([str(binary)], timeout=30))
            extracted = run(["python3", str(EXTRACT), "--lang", "c++",
                             "-o", str(envelope), str(path)])
            if extracted.returncode:
                raise SystemExit(name + ": extraction failed\n" + extracted.stderr)
            model = run([str(RUNNER), "--single", str(envelope), "4096"])
            if value(model) != expected or any(binary.returncode != expected for binary in binaries):
                raise SystemExit(name + ": model/native disagreement")
    print("C++ bool/enum-class rows: 2/2 source-derived MATCH, O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
