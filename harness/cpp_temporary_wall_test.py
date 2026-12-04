#!/usr/bin/env python3
"""Source-derived C++23 temporary/materialization rows for the front door."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("temporary-member-read", "struct S{int x;}; int main(){ return S{3}.x==3?0:1; }", 3,
     "C++ static or functional cast is not converted"),
    ("temporary-const-reference", "int main(){ const int &r=3; return r==3?0:1; }", 3,
     "C++ reference parameter semantics are not converted"),
    ("temporary-aggregate-copy", "struct S{int x;}; int main(){ S s=S{4}; return s.x==4?0:1; }", 3,
     "C++ static or functional cast is not converted"),
    ("conditional-temporary-member", "struct S{int x;}; int main(){ return (true ? S{5} : S{6}).x==5?0:1; }", 3,
     "C++ static or functional cast is not converted"),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-temporary-wall-") as directory:
        work = Path(directory)
        for i, (name, source, expected_code, refusal) in enumerate(CASES):
            path = work / (str(i) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], timeout=30))
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            if result.returncode != expected_code or refusal not in result.stdout + result.stderr:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
    print("C++ temporary wall: 0 source-derived MATCH, 4 loud REFUSE; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
