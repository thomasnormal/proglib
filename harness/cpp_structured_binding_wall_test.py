#!/usr/bin/env python3
"""Source-derived C++23 structured-binding wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("aggregate-binding", "struct P { int x; int y; }; int main(){ P p{1,2}; auto [x,y]=p; return x+y==3?0:1; }", 3),
    ("array-binding", "int main(){ int a[2]={1,2}; auto [x,y]=a; return x+y==3?0:1; }", 2),
    ("binding-write", "struct P { int x; int y; }; int main(){ P p{1,2}; auto [x,y]=p; x=4; return p.x==4?0:1; }", 3),
    ("reference-binding", "struct P { int x; int y; }; int main(){ P p{1,2}; auto &[x,y]=p; x=4; return p.x==4?0:1; }", 3),
]


def run(command, timeout=180):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    tmp_root = Path(os.environ.get("TMPDIR", str(ROOT / "tmp")))
    tmp_root.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cpp-structured-binding-wall-",
                                      dir=str(tmp_root)) as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            native_code = None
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
                observed = native.returncode
                if native_code is None:
                    native_code = observed
                elif observed != native_code:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([
                str(LEANC), "--lang", "c++", str(path), "--cache",
                str(work / "cache"), "--fuel", "4096", "--compare", "--json",
            ])
            if result.returncode != expected:
                raise SystemExit(name + ": unexpected front-door verdict\n" +
                                 result.stdout + result.stderr)
    print("C++ structured-binding wall: 4/4 source-derived rows; "
          "native O0/O2/ASan+UBSan agree")
    print("Rows: aggregate-binding REFUSE, array-binding EXTRACT, "
          "binding-write REFUSE, reference-binding REFUSE")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
