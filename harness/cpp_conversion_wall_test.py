#!/usr/bin/env python3
"""Source-derived C++23 conversion-function wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("conversion-int", "struct S { operator int() const { return 3; } }; int main(){ S s; return static_cast<int>(s)==3?0:1; }", "unsupported C++ record child 'CXXConversionDecl'"),
    ("conversion-bool", "struct S { explicit operator bool() const { return true; } }; int main(){ S s; return static_cast<bool>(s)?0:1; }", "unsupported C++ record child 'CXXConversionDecl'"),
    ("conversion-pointer", "struct S { operator const int*() const { return nullptr; } }; int main(){ S s; return static_cast<const int*>(s)==nullptr?0:1; }", "unsupported C++ record child 'CXXConversionDecl'"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-conversion-wall-") as directory:
        work = Path(directory)
        for index, (name, source, refusal) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = run([str(binary)], timeout=30)
                if native.returncode != 0:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            output = result.stdout + result.stderr
            if refusal not in output:
                raise SystemExit(name + ": expected loud conversion refusal\n" + output)
    print("C++ conversion wall: 0 source-derived MATCH, 3 loud REFUSE; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
