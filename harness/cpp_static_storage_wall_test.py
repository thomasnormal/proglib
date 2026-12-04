#!/usr/bin/env python3
"""Source-derived C++23 static-object storage wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

CASES = [
    ("local-static-initialized", "int main(){ static int n=3; return n==3?0:1; }", None),
    ("local-static-zero-initialized", "int main(){ static int n; return n==0?0:1; }", None),
    ("local-static-const", "int main(){ static const int n=3; return n==3?0:1; }", None),
    ("local-static-array", "int main(){ static int a[2]={1,2}; return a[1]==2?0:1; }",
     "C++ dynamic local static initialization is not converted"),
]


def run(command, cwd, timeout=120):
    return subprocess.run(command, cwd=str(cwd), capture_output=True,
                          text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-static-storage-wall-") as directory:
        work = Path(directory)
        matches = refusals = 0
        for index, (name, source, refusal) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)], ROOT)
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], ROOT, timeout=30))
            if any(result.returncode != 0 for result in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"], ROOT)
            expected_code = 3 if refusal else 0
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
            if refusal and refusal not in result.stdout + result.stderr:
                raise SystemExit(name + ": missing refusal reason\n" +
                                 result.stdout + result.stderr)
            if refusal:
                refusals += 1
            else:
                matches += 1
    print("C++ static-storage wall: %d/%d MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree" %
          (matches, len(CASES), refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
