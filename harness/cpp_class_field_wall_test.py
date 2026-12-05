#!/usr/bin/env python3
"""Source-derived C++ class-field wall rows for the shared runner."""

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("field-read", "struct C { unsigned x; }; int main(){ C c{4}; return c.x==4?0:1; }", "MATCH"),
    ("field-write", "struct C { unsigned x; }; int main(){ C c{1}; c.x=4; return c.x==4?0:1; }", "REFUSE"),
    ("field-array", "struct C { unsigned x[2]; }; int main(){ C c{{1,2}}; return c.x[0]+c.x[1]==3?0:1; }", "MATCH"),
    ("field-pointer", "struct C { unsigned x; }; int main(){ C c{4}; C* p=&c; return p->x==4?0:1; }", "MATCH"),
]

def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-class-field-wall-") as directory:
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
            expected_code = 0 if expected == "MATCH" else 3
            if result.returncode != expected_code:
                raise SystemExit(name + ": unexpected front-door verdict\n" + result.stdout + result.stderr)
            if any(item.returncode != 0 for item in native):
                raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
    print("C++ class-field wall: 3 MATCH, 1 loud REFUSE, native O0/O2/ASan+UBSan agree")

if __name__ == "__main__":
    raise SystemExit(main())
