#!/usr/bin/env python3
"""Source-derived C++23 constructor-initializer wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

CASES = [
    ("member-initializer", "struct C{int x; C(int v):x(v){} }; int main(){C c(3); return c.x==3?0:1;}", 3, "C++ construction semantics are not converted"),
    ("base-initializer", "struct B{int x; B(int v):x(v){} }; struct C:B{C():B(4){} }; int main(){C c; return c.x==4?0:1;}", 2, "C++ base constructor initializer is not converted"),
    ("delegating-initializer", "struct C{int x; C():C(5){} C(int v):x(v){} }; int main(){C c; return c.x==5?0:1;}", 2, "C++ delegating constructor initializer is not converted"),
    ("default-member-initializer", "struct C{int x=4; C(){} }; int main(){C c; return c.x==4?0:1;}", 3, "C++ construction semantics are not converted"),
]


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-constructor-wall-") as directory:
        work = Path(directory)
        for index, (name, source, expected_code, refusal) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = subprocess.run(flags + [str(path), "-o", str(binary)],
                                          capture_output=True, text=True, timeout=90)
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = subprocess.run([str(binary)], capture_output=True,
                                        text=True, timeout=30)
                if native.returncode:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = subprocess.run(
                [str(LEANC), "--lang", "c++", str(path), "--cache", str(work / "cache"),
                 "--fuel", "4096", "--compare", "--json"],
                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
            if refusal not in result.stdout + result.stderr:
                raise SystemExit(name + ": missing refusal reason\n" +
                                 result.stdout + result.stderr)
    print("C++ constructor-initializer wall: 4/4 loud boundaries; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
