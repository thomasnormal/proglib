#!/usr/bin/env python3
"""Differential rows for the parser-native C++ enum member-setter slice."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"

ROWS = [
    ("enum-setter", "enum E{zero=0,done=9}; struct C{E value; void set(E x){value=x;}}; int main(){C c{}; C* p=&c; p->set(done); return c.value==done?0:1;}", True, True),
    ("enum-setter-cast", "enum E{zero=0,done=9}; struct C{E value; void set(E x){value=x;}}; int main(){C c{}; C* p=&c; p->set(static_cast<E>(done)); return c.value==done?0:1;}", True, False),
    ("enum-setter-int", "enum E{zero=0,done=9}; struct C{E value; void set(E x){value=x;}}; int main(){C c{}; C* p=&c; p->set(9); return c.value==done?0:1;}", False, False),
]


def run(command, timeout=120):
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX")
    if not clang:
        raise SystemExit("LEAN_C_CLANGXX must select pinned Clang 21.1.8")
    version = run([clang, "--version"])
    if version.returncode or "clang version 21.1.8" not in version.stdout:
        raise SystemExit("pinned Clang 21.1.8 required\n" + version.stdout + version.stderr)
    matched = []
    refused = []
    with tempfile.TemporaryDirectory(prefix="cpp-enum-member-setter-", dir=ROOT / "tmp") as directory:
        work = Path(directory)
        cache = work / "cache"
        for index, (name, source, should_compile, should_match) in enumerate(ROWS):
            path = work / f"{index}.cpp"
            path.write_text(source)
            if not should_compile:
                compiled = run([clang, "--no-default-config", "-std=c++23", str(path), "-o", str(work / f"{index}-bad")])
                if compiled.returncode == 0:
                    raise SystemExit(f"{name}: expected compiler refusal")
                refused.append(name + ":compiler")
                continue
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / f"{index}-{suffix}"
                flags = [clang, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(flags + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(f"{name} {suffix}: native compile failed\n{compiled.stderr}")
                executed = run([str(binary)])
                if executed.returncode:
                    raise SystemExit(f"{name} {suffix}: native return {executed.returncode}")
            model = run([str(LEANC), "--lang", "c++", "--compare", "--fuel", "4096",
                         "--cache", str(cache), "--json", str(path)])
            output = model.stdout + model.stderr
            if should_match:
                if model.returncode != 0 or '"verdict": "MODEL"' not in output or '"value": "0"' not in output:
                    raise SystemExit(f"{name}: expected MATCH\n{output}")
                matched.append(name)
            else:
                if model.returncode != 3 or '"verdict": "REFUSE"' not in output:
                    raise SystemExit(f"{name}: expected loud refusal\n{output}")
                refused.append(name)
    print("C++ enum member-setter differential: %d MATCH, %d REFUSE, native O0/O2/ASan+UBSan agree" %
          (len(matched), len(refused)))
    print("MATCH rows: " + ", ".join(matched))
    print("REFUSE rows: " + ", ".join(refused))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
