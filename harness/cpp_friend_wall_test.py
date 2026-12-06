#!/usr/bin/env python3
"""Source-derived C++23 friend declaration wall rows."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("friend-function", "struct S { friend int f(S); }; int f(S){ return 0; } int main(){ S s; return f(s); }", "unsupported C++ record child 'FriendDecl'"),
    ("friend-class", "class B; class A { friend class B; }; class B {}; int main(){ return 0; }", "unsupported C++ record child 'FriendDecl'"),
    ("template-friend", "template<class T> struct A { friend void f(A) {} }; int main(){ A<int> a; f(a); return 0; }", "C++ construction semantics are not converted"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), text=True,
                          capture_output=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-friend-wall-") as directory:
        work = Path(directory)
        for index, (name, source, refusal) in enumerate(CASES):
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
                if native.returncode != 0:
                    raise SystemExit(name + ": native O0/O2/sanitizer disagreement")
            result = run([str(LEANC), "--lang", "c++", str(path), "--cache",
                          str(work / "cache"), "--fuel", "4096", "--compare", "--json"])
            output = result.stdout + result.stderr
            if refusal not in output:
                raise SystemExit(name + ": expected loud friend refusal\n" + output)
    print("C++ friend wall: 0 source-derived MATCH, 3 loud REFUSE/EXTRACT; native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
