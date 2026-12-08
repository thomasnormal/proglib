#!/usr/bin/env python3
"""Replay the permanent C1-S7 pointer/VLA clean-room rows."""
from __future__ import print_function
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ROWS = sorted((ROOT / "harness" / "c_audit_battery" / "audit12" / "s7_cleanroom").glob("*.c"))
MANIFEST = ROOT / "harness" / "c_s7_cleanroom_manifest.json"

def run(command, cwd, timeout=60):
    return subprocess.run(command, cwd=str(cwd), capture_output=True, text=True,
                          timeout=timeout, check=False)

def main():
    clang = os.environ.get("LEAN_C_CLANG")
    gcc = os.environ.get("LEAN_C_GCC", "gcc")
    if not clang:
        print("C1-S7 clean-room rows: SKIP (LEAN_C_CLANG is not configured)")
        return 0
    if len(ROWS) != 40:
        raise SystemExit("C1-S7 clean-room rows are missing")
    entries = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if len(entries) != len(ROWS):
        raise SystemExit("C1-S7 manifest row count does not match sources")
    by_name = {entry["source_file"].rsplit("/", 1)[-1]: entry for entry in entries}
    if set(by_name) != {source.name for source in ROWS}:
        raise SystemExit("C1-S7 manifest source set does not match sources")
    with tempfile.TemporaryDirectory(prefix="c-s7-cleanroom-", dir=os.environ.get("TMPDIR")) as directory:
        work = Path(directory)
        for source in ROWS:
            entry = by_name[source.name]
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            if digest != entry["source_sha256"]:
                raise SystemExit(source.name + ": source hash differs from manifest")
            observations = []
            for compiler, standard in ((clang, "c23"), (gcc, "c2x")):
                for opt in ("-O0", "-O2"):
                    binary = work / (source.stem + "-" + Path(compiler).name + opt[1:])
                    built = run([compiler, "-std=" + standard, opt, "-g",
                                 "-D_FORTIFY_SOURCE=0", "-fno-strict-aliasing",
                                 str(source), "-o", str(binary)], ROOT)
                    if built.returncode:
                        raise SystemExit(source.name + ": compile failed\n" + built.stderr)
                    result = run([str(binary)], ROOT)
                    observations.append((result.returncode, result.stdout, result.stderr))
            if len(set(observations)) != 1:
                raise SystemExit(source.name + ": Clang/GCC O0/O2 disagreement")
            expected = (entry["native_return"], entry["native_stdout"], "")
            if observations[0] != expected:
                raise SystemExit(source.name + ": native result differs from manifest")
            sanitizer = work / (source.stem + "-sanitizer")
            built = run([clang, "-std=c23", "-O0", "-g", "-D_FORTIFY_SOURCE=0",
                         "-fno-strict-aliasing", "-fsanitize=undefined,address",
                         "-fno-sanitize-recover=all", str(source), "-o", str(sanitizer)], ROOT)
            if built.returncode:
                raise SystemExit(source.name + ": sanitizer compile failed\n" + built.stderr)
            result = run([str(sanitizer)], ROOT)
            if result.returncode != entry["native_return"] or result.stdout != entry["native_stdout"] or result.stderr:
                raise SystemExit(source.name + ": sanitizer result differs or reports diagnostics")
    print("C1-S7 clean-room rows: 40 source programs, Clang/GCC O0/O2 agree")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
