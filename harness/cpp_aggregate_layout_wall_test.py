#!/usr/bin/env python3
"""Source-derived C++23 aggregate-layout wall rows."""
from __future__ import print_function
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("struct-array-index", "struct R { int x; }; int main(){ R a[2]={{3},{7}}; return a[1].x==7?0:1; }", "MATCH"),
    ("nested-struct-array", "struct R { int x; }; struct S { R rows[2]; }; int main(){ S s={{{3},{7}}}; return s.rows[1].x==7?0:1; }", "MATCH"),
    ("union-array-index", "union U { int x; }; int main(){ U a[2]={{.x=3},{.x=7}}; return a[1].x==7?0:1; }", "EXTRACT"),
    ("struct-array-pointer", "struct R { int x; }; int main(){ R a[2]={{3},{7}}; R *p=a; return (p+1)->x==7?0:1; }", "MATCH"),
]

def run(cmd, timeout=300):
    return subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)

def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-aggregate-layout-wall-") as directory:
        work = Path(directory)
        for i, (name, source, expected) in enumerate(CASES):
            path = work / (str(i) + ".cpp")
            path.write_text(source, encoding="utf-8")
            natives = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                built = run(flags + [str(path), "-o", str(binary)])
                if built.returncode:
                    raise SystemExit(name + ": native compile failed\n" + built.stderr)
                natives.append(run([str(binary)], timeout=30))
            if any(r.returncode != 0 for r in natives):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache", str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            code = {"MATCH": 0, "REFUSE": 3, "EXTRACT": 2}[expected]
            if result.returncode != code:
                raise SystemExit(name + ": unexpected front-door result\n" + result.stdout + result.stderr)
    print("C++ aggregate-layout wall: 3 MATCH, 1 EXTRACT; native O0/O2/ASan+UBSan agree")

if __name__ == "__main__":
    raise SystemExit(main())
