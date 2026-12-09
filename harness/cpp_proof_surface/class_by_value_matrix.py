#!/usr/bin/env python3
"""Pinned native/refusal matrix for C++ class construction combinations."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CLANG = os.environ.get("LEAN_C_CLANGXX", "clang++")
CASES = {
    "direct_ctor": "struct B{int x; B(int v):x(v){}}; int main(){B b(3); return b.x==3?0:1;}",
    "copy_ctor": "struct B{int x; B(int v):x(v){} B(const B& o):x(o.x+1){}}; int main(){B a(3); B b(a); return b.x==4?0:1;}",
    "move_ctor": "#include <utility>\nstruct B{int x; B(int v):x(v){} B(B&& o):x(o.x+2){}}; int main(){B a(3); B b(static_cast<B&&>(a)); return b.x==5?0:1;}",
    "by_value_parameter": "struct B{int x; B(int v):x(v){}}; int f(B b){return b.x;} int main(){return f(B(3))==3?0:1;}",
    "return_by_value": "struct B{int x; B(int v):x(v){}}; B f(){return B(3);} int main(){return f().x==3?0:1;}",
    "temporary_argument": "struct B{int x; B(int v):x(v){}}; int f(const B& b){return b.x;} int main(){return f(B(3))==3?0:1;}",
    "two_objects": "struct B{int x; B(int v):x(v){}}; int main(){B a(1); B b(2); return a.x+b.x==3?0:1;}",
    "copy_and_move": "struct B{int x; B(int v):x(v){} B(const B& o):x(o.x+1){} B(B&& o):x(o.x+2){}}; int main(){B a(3); B b(a); B c(static_cast<B&&>(a)); return b.x+c.x==9?0:1;}",
}


def native(clang, source, option, sanitizer, binary):
    flags = [clang, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
    if sanitizer:
        flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
    compile = subprocess.run(flags + [str(source), "-o", str(binary)], capture_output=True, text=True)
    if compile.returncode:
        return {"verdict": "ORACLE", "detail": compile.stderr[-1000:]}
    run = subprocess.run([str(binary)], capture_output=True, text=True)
    return {"returncode": run.returncode, "stdout": run.stdout, "stderr": run.stderr}


def main():
    cache = Path(os.environ.get("TMPDIR", "/tmp")) / "cpp-class-matrix-cache"
    cache.mkdir(parents=True, exist_ok=True)
    rows = []
    with tempfile.TemporaryDirectory(prefix="cpp-class-matrix-") as temp:
        work = Path(temp)
        for name, text in CASES.items():
            source = work / (name + ".cpp")
            source.write_text(text)
            native_rows = {}
            for option, label in (("-O0", "o0"), ("-O2", "o2")):
                native_rows[label] = native(CLANG, source, option, False, work / (name + "." + label))
            native_rows["sanitizer"] = native(CLANG, source, "-O0", True, work / (name + ".san"))
            result = subprocess.run(
                ["python3", str(ROOT / "tools/leanc"), "--lang", "c++", "--compare",
                 "--fuel", "20000", "--cache", str(cache), "--json", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=180,
            )
            payload = json.loads(result.stdout) if result.stdout.strip().startswith("{") else None
            model = (payload or {}).get("evidence", {}).get("model", {})
            detail = model.get("detail", result.stderr.strip())
            if detail:
                detail = detail.splitlines()[0]
            rows.append({
                "id": name,
                "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "native": native_rows,
                "model": {"verdict": model.get("verdict", "EXTRACT"),
                          "detail": detail},
            })
    output = Path(__file__).with_name("class_by_value_matrix.json")
    output.write_text(json.dumps({"format": "cpp-class-by-value-matrix-1", "rows": rows}, indent=2, sort_keys=True) + "\n")
    matches = sum(row["model"]["verdict"] == "MATCH" for row in rows)
    refuses = sum(row["model"]["verdict"] in ("REFUSE", "EXTRACT") for row in rows)
    print(f"C++ class-by-value matrix rows={len(rows)} match={matches} refuse={refuses}")
    return 0 if matches == 0 and refuses == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
