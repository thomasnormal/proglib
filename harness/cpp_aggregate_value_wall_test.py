#!/usr/bin/env python3
"""Source-derived C++ aggregate-value wall rows for the shared runner."""

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("struct-copy", "struct R { unsigned x; }; int main(){ R a{3}; R b=a; return b.x==3?0:1; }", "MATCH"),
    ("nested-struct-copy", "struct I { unsigned x; }; struct O { I i; }; int main(){ I i{3}; O a{i}; O b=a; return b.i.x==3?0:1; }", "MATCH"),
    ("struct-return", "struct R { unsigned x; }; R f(){ return R{3}; } int main(){ return f().x==3?0:1; }", "REFUSE"),
    ("struct-parameter", "struct R { unsigned x; }; unsigned f(R r){ return r.x; } int main(){ return f(R{3})==3?0:1; }", "REFUSE"),
    ("nested-user-copy-control", "struct I { unsigned x; I(unsigned v):x(v){} I(const I& other):x(other.x){} }; struct O { I i; }; int main(){ I i{3}; O a{i}; O b=a; return b.i.x==3?0:1; }", "REFUSE"),
    ("struct-user-constructor-control", "struct R { unsigned x; R(unsigned v):x(v){} }; int main(){ R a(3); R b=a; return b.x==3?0:1; }", "MATCH"),
    ("union-copy", "union U { unsigned x; }; int main(){ U a{.x=3}; U b=a; return b.x==3?0:1; }", "EXTRACT"),
]

def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-aggregate-value-wall-") as directory:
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
                                    capture_output=True, text=True, timeout=180)
            expected_code = 0 if expected == "MATCH" else 2 if expected == "EXTRACT" else 3
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door verdict\n" + result.stdout + result.stderr)
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
    print("C++ aggregate-value wall: 3 MATCH, 2 loud REFUSE, 1 EXTRACT, native O0/O2/ASan+UBSan agree")

if __name__ == "__main__":
    raise SystemExit(main())
