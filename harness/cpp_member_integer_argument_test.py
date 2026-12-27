#!/usr/bin/env python3
"""Source-derived differential rows for direct integer member-call arguments."""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ROWS = [
    ("direct-int-zero", "struct C{int x; int add(int y) const{return x+y;}}; int main(){C c{4}; return c.add(0)-4;}", True, True),
    ("direct-int-nonzero", "struct C{int x; int add(int y) const{return x+y;}}; int main(){C c{4}; return c.add(7)-11;}", True, True),
    ("integral-cast-wrapper", "struct C{int x; int add(int y) const{return x+y;}}; int main(){C c{4}; return c.add(static_cast<int>(7))-11;}", True, False),
    ("parameter-mismatch", "struct C{int x; long add(long y) const{return x+y;}}; int main(){C c{4}; return c.add(7)-11;}", True, False),
    ("variadic-tail", "struct C{int add(int y, ...) const{return y;}}; int main(){C c{}; return c.add(7, 9)-7;}", True, False),
    ("const-receiver", "struct C{int x; int add(int y) const{return x+y;}}; int main(){const C c{4}; return c.add(7)-11;}", True, True),
    ("nonconst-on-const", "struct C{int x; int add(int y){return x+y;}}; int main(){const C c{4}; return c.add(7)-11;}", False, False),
    ("pointer-receiver", "struct C{int x; int add(int y) const{return x+y;}}; int main(){C c{4}; C* p=&c; return p->add(7)-11;}", True, False),
    ("negative-direct-int", "struct C{int add(int y) const{return y;}}; int main(){C c{}; return c.add(-7)+7;}", True, False),
]

def run(command, timeout=60):
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=timeout)

def main():
    clang = os.environ.get("LEAN_C_CLANGXX")
    if not clang:
        raise SystemExit("LEAN_C_CLANGXX must select pinned Clang 21.1.8")
    version = run([clang, "--version"])
    if version.returncode or "clang version 21.1.8" not in version.stdout:
        raise SystemExit("pinned Clang 21.1.8 required\n" + version.stdout + version.stderr)
    leanc = ROOT / "tools" / "leanc"
    native_rows = []
    model_rows = []
    compile_refusals = []
    with tempfile.TemporaryDirectory(prefix="cpp-direct-int-member-", dir=ROOT / "tmp") as directory:
        work = Path(directory)
        cache = work / "cache"
        for index, (name, source, should_compile, should_model) in enumerate(ROWS):
            path = work / f"{index}.cpp"
            path.write_text(source)
            if not should_compile:
                command = [clang, "--no-default-config", "-std=c++23", "-fno-strict-aliasing", str(path), "-o", str(work / f"{index}-bad")]
                compiled = run(command)
                if compiled.returncode == 0:
                    raise SystemExit(f"{name}: expected compiler refusal")
                compile_refusals.append(name)
                continue
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "ubsan")):
                binary = work / f"{index}-{suffix}"
                command = [clang, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
                if suffix == "ubsan":
                    command += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                compiled = run(command + [str(path), "-o", str(binary)])
                if compiled.returncode:
                    raise SystemExit(f"{name} {suffix}: compile failed\n{compiled.stderr}")
                executed = run([str(binary)])
                if executed.returncode:
                    raise SystemExit(f"{name} {suffix}: native return {executed.returncode}")
            native_rows.append(name)
            model = run([str(leanc), "--lang", "c++", "--compare", "--fuel", "4096", "--cache", str(cache), "--json", str(path)])
            if should_model:
                if model.returncode != 0:
                    raise SystemExit(f"{name}: expected model match, rc={model.returncode}\n{model.stdout}{model.stderr}")
                model_rows.append(name + ":MATCH")
            else:
                if model.returncode != 3:
                    raise SystemExit(f"{name}: expected loud model refusal, rc={model.returncode}\n{model.stdout}{model.stderr}")
                model_rows.append(name + ":REFUSE")
            (work / f"{name}.model.txt").write_text(model.stdout + model.stderr)
    print("direct-int member differential: Clang 21.1.8, native O0/O2/UBSan rows=" + ",".join(native_rows))
    print("compiler-refusal rows=" + ",".join(compile_refusals))
    print("model refusal rows=" + ",".join(model_rows))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
