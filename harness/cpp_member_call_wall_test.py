#!/usr/bin/env python3
"""Clean-room C++ member-call wall rows with native oracle agreement."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEANC = ROOT / "tools" / "leanc"
CASES = [
    ("const_member_read", "struct C{int x; int get() const{return x;}}; int main(){C c{4}; return c.get()-4;}", 0, None),
    ("mutating_member", "struct C{int x; void set(int y){x=y;}}; int main(){C c{0}; c.set(4); return c.x-4;}", 0, None),
    ("mutating_member_computed", "struct C{int x; void set(int y){x=y+1;}}; int main(){C c{0}; c.set(4); return c.x-5;}", 0, None),
    ("mutating_member_conditional", "struct C{int x; void set(int y){if(y>0)x=y;}}; int main(){C c{0}; c.set(4); return c.x-4;}", 0, None),
    ("member_chain", "struct C{int x; int get() const{return x;}}; int main(){C c{4}; return c.get()+c.get()-8;}", 0, None),
    ("static_member", "struct C{static int get(){return 4;}}; int main(){return C::get()-4;}", None, "C++ direct call has no C++ call rule"),
    ("arrow_member", "struct C{int x; int get() const{return x;}}; int main(){C c{4}; C *p=&c; return p->get()-4;}", None, "C++ member call has no sequencing rule"),
    ("member_with_argument", "struct C{int x; int add(int y) const{return x+y;}}; int main(){C c{4}; return c.add(3)-7;}", 0, None),
    ("member_side_effect", "struct C{int x; int bump(){return ++x;}}; int main(){C c{0}; return c.bump()+c.bump()-3;}", None, "C++ increment semantics are not converted"),
    ("member_overload", "struct C{int get(int) const{return 1;} int get(long) const{return 2;}}; int main(){C c; return c.get(1)-1;}", 0, None),
    ("member_object_arg", "struct C{int get() const{return 4;}}; int use(C c){return c.get();} int main(){return use(C{})-4;}", None, "C++ direct call has no C++ call rule"),
    ("member_nested", "struct Inner{int x; int get() const{return x;}}; struct Outer{Inner i;}; int main(){Outer o{{4}}; return o.i.get()-4;}", 0, None),
    ("arrow_mutating_member", "struct C{int x; void set(int y){x=y;}}; int main(){C c{0}; C *p=&c; p->set(4); return c.x-4;}", None, "C++ member call has no sequencing rule"),
]


def run(cmd, timeout=120):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    matched = []
    refused = []
    hung = []
    with tempfile.TemporaryDirectory(prefix="cpp-member-wall-") as directory:
        work = Path(directory)
        for i, (name, source, expected, reason) in enumerate(CASES):
            path = work / f"{i}.cpp"
            path.write_text(source)
            native_hung = False
            for option, suffix in (("-O0", "o0"), ("-O2", "o2"), ("-O0", "san")):
                binary = work / f"{i}.{suffix}"
                flags = [clang, "--no-default-config", "-std=c++23", option,
                         "-fno-strict-aliasing"]
                if suffix == "san":
                    flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
                try:
                    compiled = run(flags + [str(path), "-o", str(binary)])
                except subprocess.TimeoutExpired:
                    native_hung = True
                    break
                if compiled.returncode:
                    raise SystemExit(name + ": native compile failed\n" + compiled.stderr)
                native = run([str(binary)], timeout=30)
                if native.returncode != 0:
                    raise SystemExit(name + ": native result changed")
            if native_hung:
                hung.append(name)
                continue
            result = run([str(LEANC), "--lang", "c++", "--compare", "--fuel", "4096",
                          "--cache", str(work / "cache"), "--json", str(path)])
            output = result.stdout + result.stderr
            if expected is not None:
                if result.returncode != 0 or '"verdict": "MODEL"' not in output or '"value": "%d"' % expected not in output:
                    raise SystemExit(name + ": expected MATCH\n" + output)
                matched.append(name)
                continue
            if result.returncode != 3 or reason not in output:
                raise SystemExit(name + ": expected loud member-call refusal\n" + result.stdout + result.stderr)
            refused.append(name)
    print("C++ member-call wall: %d MATCH, %d REFUSE rows, %d HUNG rows" % (len(matched), len(refused), len(hung)))
    if matched:
        print("source-derived MATCH rows: " + ", ".join(matched))
    print("source-derived REFUSE rows: " + ", ".join(refused))
    if hung:
        print("no oracle result is claimed for HUNG rows: " + ", ".join(hung))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
