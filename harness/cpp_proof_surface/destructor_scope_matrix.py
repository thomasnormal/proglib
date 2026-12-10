#!/usr/bin/env python3
"""Pinned native/refusal matrix for C++ destructor-bearing flow exits."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CLANG = os.environ.get("LEAN_C_CLANGXX", "clang++")
CASES = {
    "return": "struct D{~D(){}}; int f(){D d; return 0;} int main(){return f();}",
    "break": "struct D{~D(){}}; int main(){for(int i=0;i<2;++i){D d; break;} return 0;}",
    "continue": "struct D{~D(){}}; int main(){for(int i=0;i<2;++i){D d; continue;} return 0;}",
    "goto": "struct D{~D(){}}; int main(){{D d; goto done;} done: return 0;}",
    "nested": "struct D{~D(){}}; int main(){{D outer; {D inner; return 0;}}}",
    "while": "struct D{~D(){}}; int main(){int i=0; while(i++<1){D d;} return 0;}",
}


def native(source, option, sanitizer, binary):
    flags = [CLANG, "--no-default-config", "-std=c++23", option, "-fno-strict-aliasing"]
    if sanitizer:
        flags += ["-fsanitize=undefined,address", "-fno-sanitize-recover=all"]
    compile = subprocess.run(flags + [str(source), "-o", str(binary)], capture_output=True, text=True)
    if compile.returncode:
        return {"verdict": "ORACLE", "detail": compile.stderr[-500:]}
    run = subprocess.run([str(binary)], capture_output=True, text=True)
    return {"returncode": run.returncode}


def main():
    cache = Path(os.environ.get("TMPDIR", "/tmp")) / "cpp-dtor-matrix-cache"
    cache.mkdir(parents=True, exist_ok=True)
    rows = []
    with tempfile.TemporaryDirectory(prefix="cpp-dtor-matrix-") as temp:
        work = Path(temp)
        for name, text in CASES.items():
            source = work / (name + ".cpp")
            source.write_text(text)
            native_rows = {label: native(source, option, False, work / (name + label))
                           for option, label in (("-O0", "o0"), ("-O2", "o2"))}
            native_rows["sanitizer"] = native(source, "-O0", True, work / (name + "san"))
            result = subprocess.run(
                ["python3", str(ROOT / "tools/leanc"), "--lang", "c++", "--compare",
                 "--fuel", "20000", "--cache", str(cache), "--json", str(source)],
                cwd=ROOT, capture_output=True, text=True, timeout=180,
            )
            payload = json.loads(result.stdout) if result.stdout.strip().startswith("{") else None
            model = (payload or {}).get("evidence", {}).get("model", {})
            detail = model.get("detail", result.stderr.strip())
            rows.append({"id": name, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                         "native": native_rows,
                         "model": {"verdict": model.get("verdict", "EXTRACT"),
                                   "detail": detail.splitlines()[0] if detail else ""}})
    output = Path(__file__).with_name("destructor_scope_matrix.json")
    output.write_text(json.dumps({"format": "cpp-destructor-scope-matrix-1", "rows": rows}, indent=2, sort_keys=True) + "\n")
    refuses = sum(row["model"]["verdict"] in ("REFUSE", "EXTRACT") for row in rows)
    print(f"C++ destructor-scope matrix rows={len(rows)} refuse={refuses}")
    return 0 if refuses == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
