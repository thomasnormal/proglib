#!/usr/bin/env python3
"""Source-derived C++ object/member wall rows for the shared runner."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("member-function-this", "struct C { unsigned x; unsigned f(unsigned a) const { return a+x; } }; int main(){ C c{2}; return c.f(3)==5?0:1; }", "REFUSE"),
    ("member-function-write-this", "struct C { unsigned x; void add(unsigned a) { x=x+a; } unsigned get() const { return x; } }; int main(){ C c{2}; c.add(3); return c.get()==5?0:1; }", "REFUSE"),
    ("local-struct-object", "struct R { unsigned x, y; }; int main(){ R r{}; r.x=2; r.y=3; return r.x+r.y==5?0:1; }", "REFUSE"),
    ("local-array-object", "int main(){ unsigned a[4]={0,0,0,0}; a[2]=5; return a[2]==5?0:1; }", "REFUSE"),
    ("function-local-static-constant", "unsigned f(unsigned b){ static const unsigned k=16; return b+k; } int main(){ return f(2)==18?0:1; }", "REFUSE"),
    ("unlikely-statement-attribute", "unsigned f(unsigned a,unsigned b){ if(a>b) [[unlikely]] return 1; return 0; } int main(){ return f(2,1)==1?0:1; }", "REFUSE"),
    ("const-scalar-object", "int main(){ const unsigned x=3; return x==3?0:1; }", "MATCH"),
]


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-object-wall-") as directory:
        work = Path(directory)
        for i, (name, source, expected) in enumerate(CASES):
            path = work / (str(i) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native = []
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / (str(i) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = subprocess.run(flags + [str(path), "-o", str(binary)],
                                          capture_output=True, text=True, timeout=90)
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native.append(subprocess.run([str(binary)], capture_output=True,
                                             text=True, timeout=30))
            result = subprocess.run([str(LEANC), "--lang", "c++", str(path),
                                     "--cache", str(work / "cache"), "--fuel", "4096",
                                     "--compare", "--json"], cwd=str(ROOT),
                                    capture_output=True, text=True, timeout=120)
            expected_code = 3 if expected == "REFUSE" else 0
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected object result\n" + result.stdout + result.stderr)
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
    print("C++ object wall: 6 loud REFUSE and 1 MATCH, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
