#!/usr/bin/env python3
"""Source-derived C++ default-member-initializer wall row."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"


def main():
    source = "struct C { unsigned x=2; unsigned y=3; }; int main(){ C c{}; return c.x+c.y==5?0:1; }"
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-default-init-") as directory:
        work = Path(directory)
        path = work / "default.cpp"
        path.write_text(source, encoding="utf-8")
        for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
            binary = work / suffix
            flags = [clang, "--no-default-config", "-std=c++23", option,
                     "-fno-strict-aliasing"]
            if suffix == "san":
                flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
            compiled = subprocess.run(flags + [str(path), "-o", str(binary)],
                                      capture_output=True, text=True, timeout=90)
            if compiled.returncode:
                raise SystemExit("native compile failed\n" + compiled.stderr)
            native = subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)
            if native.returncode != 0:
                raise SystemExit("native O0/O2/sanitizer disagreement")
        result = subprocess.run([str(LEANC), "--lang", "c++", str(path), "--cache",
                                 str(work / "cache"), "--fuel", "4096", "--compare", "--json"],
                                cwd=str(ROOT), capture_output=True, text=True, timeout=120)
        if result.returncode not in (2, 3) or "unsupported C++ field child 'ImplicitCastExpr'" not in result.stdout + result.stderr:
            raise SystemExit("default member initialization was not a loud parser refusal\n" +
                             result.stdout + result.stderr)
    print("C++ default-member-initializer row: loud EXTRACT refusal, native O0/O2/ASan+UBSan agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
