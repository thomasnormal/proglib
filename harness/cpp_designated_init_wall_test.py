#!/usr/bin/env python3
"""Source-derived C++23 designated-initializer wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("designated-order", "struct P { int x; int y; }; int main(){ P p{.x=1,.y=2}; return p.x+p.y==3?0:1; }"),
    ("designated-reordered", "struct P { int x; int y; }; int main(){ P p{.y=2,.x=1}; return p.x+p.y==3?0:1; }"),
    ("designated-nested", "struct P { int x; int y; }; struct Q { P p; }; int main(){ Q q{.p={.x=2,.y=3}}; return q.p.x+q.p.y==5?0:1; }"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matches = []
    with tempfile.TemporaryDirectory(prefix="cpp-designated-init-wall-") as directory:
        work = Path(directory)
        for index, (name, source) in enumerate(CASES):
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
            if result.returncode or '"verdict": "MODEL"' not in output or '"value": "0"' not in output:
                raise SystemExit(name + ": expected front-door MODEL value 0\n" + output)
            matches.append(name)
    print("C++ designated-initializer wall: %d/%d source-derived MATCH; native O0/O2/ASan+UBSan agree" %
          (len(matches), len(CASES)))
    print("MATCH rows: " + ", ".join(matches))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
