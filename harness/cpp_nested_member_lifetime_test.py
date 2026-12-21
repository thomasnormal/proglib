#!/usr/bin/env python3
"""Pinned native differential rows for nested member receivers and lifetimes."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ROWS = [
    ("temporary-full-expression", "struct C{int get() const{return 7;}}; int main(){return C{}.get()-7;}"),
    ("reference-extends-lifetime", "struct C{int get() const{return 7;}}; int main(){const C& c=C{}; return c.get()-7;}"),
    ("pointer-to-nested-member", "struct I{int get() const{return 7;}}; struct O{I i;}; int main(){O o{}; I* p=&o.i; return p->get()-7;}"),
    ("const-receiver", "struct C{int get() const{return 7;}}; int main(){const C c{}; return c.get()-7;}"),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    version = run([clang, "--version"], timeout=30)
    if version.returncode or "clang version 21.1.8" not in version.stdout:
        raise SystemExit("pinned Clang 21.1.8 is required\n" + version.stdout + version.stderr)
    results = []
    with tempfile.TemporaryDirectory(prefix="cpp-nested-member-lifetime-") as directory:
        work = Path(directory)
        for index, (name, source) in enumerate(ROWS):
            path = work / f"{index}.cpp"
            path.write_text(source)
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "ubsan")):
                binary = work / f"{index}-{suffix}"
                command = [clang, "--no-default-config", "-std=c++23", option,
                           "-fno-strict-aliasing"]
                if suffix == "ubsan":
                    command += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(command + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(f"{name} {suffix}: compile failed\n{compiled.stderr}")
                executed = run([str(binary)], timeout=30)
                if executed.returncode:
                    raise SystemExit(f"{name} {suffix}: native result {executed.returncode}")
            results.append(name)
    print("C++ nested receiver/lifetime differential: Clang 21.1.8, "
          f"{len(results)} rows, O0/O2/UBSan, all native results zero")
    print("rows: " + ", ".join(results))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
