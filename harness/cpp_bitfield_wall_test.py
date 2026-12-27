#!/usr/bin/env python3
"""Source-derived C++23 bit-field access wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("unsigned-read", "struct P { unsigned x:3; unsigned y:5; }; int main(){ P p{5,17}; return p.x==5 && p.y==17 ? 0 : 1; }", '"value": "0"'),
    ("signed-init", "struct P { signed x:3; unsigned y:5; }; int main(){ P p{-2,17}; return p.x==-2 && p.y==17 ? 0 : 1; }", '"value": "0"'),
    ("unsigned-write-refusal", "struct P { unsigned x:3; unsigned y:5; }; int main(){ P p{}; p.x=6; p.y=9; return p.x==6 && p.y==9 ? 0 : 1; }", "C++ field assignment field identity or bit-field shape is not converted"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matches = []
    refusals = []
    with tempfile.TemporaryDirectory(prefix="cpp-bitfield-wall-") as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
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
                if native.returncode:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            output = result.stdout + result.stderr
            if expected not in output:
                raise SystemExit(name + ": expected front-door result missing\n" + output)
            if name in ("unsigned-read", "signed-init"):
                matches.append(name)
            else:
                refusals.append(name)
    print("C++ bit-field wall: %d/%d source-derived MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES), len(refusals)))
    print("MATCH rows: " + ", ".join(matches))
    print("REFUSE rows: " + ", ".join(refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
