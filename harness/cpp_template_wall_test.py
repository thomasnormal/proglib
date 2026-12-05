#!/usr/bin/env python3
"""Source-derived C++23 template declaration wall rows."""
from __future__ import print_function
import os, subprocess, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors/c/extract.py"
RUNNER = ROOT / ".lake/build/bin/c-torture-run"
CASES = [
    ("function-template", "template<class T> T id(T x){return x;} int main(){return id<int>(3)==3?0:1;}"),
    ("class-template", "template<class T> struct Box{T x;}; int main(){Box<int> b{3}; return b.x==3?0:1;}"),
    ("non-type-template", "template<int N> int value(){return N;} int main(){return value<3>()==3?0:1;}"),
]
def run(command, timeout=180):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True, text=True, timeout=timeout)
def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    if not RUNNER.exists():
        raise SystemExit("build c-torture-run first")
    with tempfile.TemporaryDirectory(prefix="cpp-template-wall-") as directory:
        work = Path(directory)
        extracts = refuses = 0
        for index, (name, source_text) in enumerate(CASES):
            source = work / (str(index) + ".cpp")
            source.write_text(source_text)
            native = []
            for option, suffix in [("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")]:
                binary = work / (str(index) + "." + suffix)
                flags = [clang, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(source), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(name + ": compile failed\n" + compiled.stderr)
                native.append(run([str(binary)], 30))
            if any(result.returncode != 0 for result in native):
                raise SystemExit(name + ": native disagreement")
            envelope = work / (str(index) + ".json")
            extracted = run(["python3", str(EXTRACT), "--lang", "c++", "-o", str(envelope), str(source)])
            if extracted.returncode:
                extracts += 1
                print(name, "EXTRACT", extracted.stderr.strip())
                continue
            model = run([str(RUNNER), "--single", str(envelope), "4096"])
            print(name, "REFUSE", model.stderr.strip() or model.stdout.strip())
            refuses += 1
    print("C++ template wall: %d loud REFUSE, %d EXTRACT; native O0/O2/ASan+UBSan agree" % (refuses, extracts))
if __name__ == "__main__":
    raise SystemExit(main())
