#!/usr/bin/env python3
"""Source-derived C++23 array and pointer-access rows for the front door."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("array-index-read", "int main(){ int a[3]={1,2,3}; return a[1]==2?0:1; }", 0, None),
    ("array-index-write", "int main(){ int a[3]={0,0,0}; a[1]=7; return a[1]==7?0:1; }", 0, None),
    ("pointer-index-read", "int main(){ int a[3]={1,2,3}; int *p=a; return p[2]==3?0:1; }", 0, None),
    ("pointer-arithmetic-read", "int main(){ int a[3]={1,2,3}; int *p=a+1; return *(p+1)==3?0:1; }", 0, None),
    ("array-pointer-roundtrip", "int main(){ int a[2]={4,5}; int *p=&a[0]; return *(p+1)==5?0:1; }", 0, None),
    ("pointer-index-write-wall", "int main(){ int a[3]={0,0,0}; int *p=a; p[1]=7; return p[1]==7?0:1; }", 3,
     "C++ assignment or shift semantics are not converted"),
    ("computed-index-write", "int main(){ int a[3]={0,0,0}; const int i=1; a[i]=7; return a[i]==7?0:1; }", 0, None),
    ("computed-index-arithmetic-write", "int main(){ int a[3]={0,0,0}; a[0+1]=7; return a[1]==7?0:1; }", 0, None),
    ("computed-index-call-wall", "int a[3]={0,0,0}; int f(){return 1;} int main(){ a[f()]=7; return 0; }", 3,
     "C++ assignment or shift semantics are not converted"),
    ("computed-index-write-wall", "int main(){ int a[3]={0,0,0}; int i=1; a[i]=7; return a[i]==7?0:1; }", 3,
     "C++ assignment or shift semantics are not converted"),
]


def run(command, timeout=90):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matches = []
    refusals = []
    with tempfile.TemporaryDirectory(prefix="cpp-array-wall-") as directory:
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
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door result\n" +
                                 result.stdout + result.stderr)
            if refusal:
                if refusal not in result.stdout + result.stderr:
                    raise SystemExit(name + ": refusal reason missing\n" +
                                     result.stdout + result.stderr)
                refusals.append(name)
            else:
                matches.append(name)
    print("C++ array wall: %d/%d source-derived MATCH, %d loud REFUSE; native O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES), len(refusals)))
    print("MATCH rows: " + ", ".join(matches))
    print("REFUSE rows: " + ", ".join(refusals))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
