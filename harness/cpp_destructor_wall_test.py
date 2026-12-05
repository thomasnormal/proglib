#!/usr/bin/env python3
"""Source-derived C++23 user-destructor and lifetime wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("user-destructor", "struct S { ~S() {} }; int main(){ S s; return 0; }"),
    ("destructor-member", "struct S { int x; ~S() { x=1; } }; int main(){ S s{0}; return 0; }"),
    ("explicit-destructor", "struct S { ~S() {} }; int main(){ S s; s.~S(); return 0; }"),
    ("temporary-destructor", "struct S { ~S() {} }; int main(){ S(); return 0; }"),
]
REFUSAL = "user-provided C++ destructor is not converted"


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-destructor-wall-") as directory:
        work = Path(directory)
        for index, (name, source) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], timeout=30))
            if any(result.returncode != 0 for result in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            output = result.stdout + result.stderr
            if result.returncode != 2 or REFUSAL not in output:
                raise SystemExit(name + ": expected loud destructor refusal\n" + output)
    print("C++ destructor wall: 0 source-derived MATCH, 4 loud EXTRACT; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
