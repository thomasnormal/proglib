#!/usr/bin/env python3
"""Pin current boundaries from the public C++ model/RTL packet families."""

from __future__ import print_function

import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXTRACT = ROOT / "extractors" / "c" / "extract.py"

CASES = [
    (
        "structured-sizeof",
        "struct Widget { int value; }; int width() { return sizeof(Widget); }",
        "admit",
    ),
    (
        "vector-record",
        "#include <vector>\nstruct Widget { std::vector<float> values; };\n"
        "float first_plus(const Widget& w, float x) { return w.values[0] + x; }\n"
        "int run() { return int(first_plus(Widget{{1.0f}}, 2.0f)); }",
        "admit-unsupported",
    ),
    (
        "float-rounding-contract",
        "float fused(float a, float b, float c) { return __builtin_fmaf(a, b, c); }\n"
        "int mode() { return __builtin_flt_rounds(); }",
        "admit-unsupported",
    ),
]

DEPENDENT_CASES = [
    ("dependent-alignof", "template<class T> int f() { return alignof(T); }\n"
                           "int main() { return 0; }"),
    ("dependent-sizeof", "template<class T> int f() { return sizeof(T); }\n"
                           "int main() { return 0; }"),
    ("dependent-vector-alignof", "#include <vector>\n"
                                 "template<class T> int f() { return alignof(std::vector<T>); }\n"
                                 "int main() { return 0; }")
]


def run(command, *, timeout=120):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True,
                          text=True, timeout=timeout)


def count_kind(value, kind):
    if isinstance(value, dict):
        return (value.get("kind") == kind) + sum(count_kind(item, kind)
                                                  for item in value.values())
    if isinstance(value, list):
        return sum(count_kind(item, kind) for item in value)
    return 0


def main():
    clang = os.environ.get("LEAN_C_CLANGXX", "clang++")
    with tempfile.TemporaryDirectory(prefix="cpp-model-rtl-wall-") as directory:
        work = Path(directory)
        for index, (name, source, expected) in enumerate(CASES):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            if expected == "admit-unsupported":
                native = run([clang, "--no-default-config", "-std=c++23",
                              "-O0", "-fsyntax-only", str(path)])
                if native.returncode:
                    raise SystemExit(name + ": native compile failed\n" + native.stderr)
            envelope = work / (str(index) + ".json")
            result = run(["python3", str(EXTRACT), "--lang", "c++", "--std", "c++23",
                          str(path), "-o", str(envelope)])
            if expected == "admit":
                if result.returncode != 0:
                    raise SystemExit(name + ": extraction changed\n" + result.stderr)
                document = json.loads(envelope.read_text(encoding="utf-8"))
                if not document.get("structured_types") or not document.get("structured_expr_types"):
                    raise SystemExit(name + ": parser-native structured evidence missing")
            else:
                if result.returncode != 0:
                    raise SystemExit(name + ": extraction changed\n" + result.stderr)
                document = json.loads(envelope.read_text(encoding="utf-8"))
                if count_kind(document, "Unsupported") != 2:
                    raise SystemExit(name + ": expected two explicit unsupported nodes")
        for index, (name, source) in enumerate(DEPENDENT_CASES, start=len(CASES)):
            path = work / (str(index) + ".cpp")
            path.write_text(source, encoding="utf-8")
            envelope = work / (str(index) + ".json")
            result = run(["python3", str(EXTRACT), "--lang", "c++", "--std", "c++23",
                          str(path), "-o", str(envelope)])
            if result.returncode != 0:
                raise SystemExit(name + ": dependent extraction changed\n" + result.stderr)
            document = json.loads(envelope.read_text(encoding="utf-8"))
            if count_kind(document, "Unsupported") < 1:
                raise SystemExit(name + ": expected an explicit unsupported boundary")
    print("C++ model-RTL packet wall: 2 admitted with explicit boundaries, 1 admitted with 2 unsupported nodes, 3 dependent crash variants admitted with explicit boundaries")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
