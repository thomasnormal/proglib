#!/usr/bin/env python3
from __future__ import print_function
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("empty", "struct Empty {}; struct Pair { [[no_unique_address]] Empty e; int x; }; int main(){ Pair p{}; return p.x; }"),
    ("nonempty", "struct Tag { int v; }; struct Pair { [[no_unique_address]] Tag t; int x; }; int main(){ Pair p{{7}, 3}; return p.t.v + p.x - 10; }"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True,
                          text=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-no-unique-address-wall-",
                                     dir=os.environ.get("TMPDIR")) as tmp:
        work = Path(tmp)
        for index, (name, source) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source)
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"),
                                   ("-O0", "san")):
                binary = work / (str(index) + "." + suffix)
                command = [clang, "--no-default-config", "-std=c++23", option,
                           "-fno-strict-aliasing"]
                if suffix == "san":
                    command += ["-fsanitize=undefined,address",
                                "-fno-sanitize-recover=all"]
                compiled = run(command + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                executed = run([str(binary)], 30)
                if executed.returncode:
                    raise SystemExit(name + ": native result disagrees")
            extracted = run([str(LEANC), "--lang", "c++", str(path),
                             "--cache", str(work / "cache"), "--fuel", "4096",
                             "--compare", "--json"])
            if extracted.returncode not in (0, 2):
                raise SystemExit(name + ": unexpected front-door failure\n" + extracted.stderr)
            print(name + ": " + ("front-door result" if extracted.stdout.strip() else "REFUSE"))
    print("C++ no_unique_address wall: native O0/O2/ASan+UBSan agree")


if __name__ == "__main__":
    main()
