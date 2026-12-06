#!/usr/bin/env python3
"""Replay the permanent S3 clean-room rows against both C oracles."""

from __future__ import print_function

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ROWS = sorted((ROOT / "harness" / "c_audit_battery" / "audit6" /
               "s3_cleanroom").glob("*.c"))


def run(command, timeout=60):
    return subprocess.run(command, cwd=str(ROOT), capture_output=True,
                          text=True, timeout=timeout, check=False)


def main():
    clang = os.environ.get("LEAN_C_CLANG")
    gcc = os.environ.get("LEAN_C_GCC", "gcc")
    if not clang:
        print("C1-S3 clean-room rows: SKIP (LEAN_C_CLANG is not configured)")
        return 0
    if not ROWS:
        raise SystemExit("C1-S3 clean-room rows are missing")
    with tempfile.TemporaryDirectory(prefix="c-s3-cleanroom-",
                                      dir=os.environ.get("TMPDIR")) as directory:
        work = Path(directory)
        for source in ROWS:
            observations = []
            for compiler, standard in ((clang, "c23"), (gcc, "c2x")):
                for opt in ("-O0", "-O2"):
                    binary = work / (source.stem + "-" + Path(compiler).name + opt[1:])
                    built = run([compiler, "-std=" + standard, opt, "-g",
                                 "-D_FORTIFY_SOURCE=0", "-fno-strict-aliasing",
                                 str(source), "-o", str(binary)])
                    if built.returncode:
                        raise SystemExit(source.name + ": compile failed\n" + built.stderr)
                    result = run([str(binary)])
                    observations.append((result.returncode, result.stdout, result.stderr))
            if len(set(observations)) != 1:
                raise SystemExit(source.name + ": Clang/GCC O0/O2 disagreement")
    print("C1-S3 clean-room rows: %d source programs, Clang/GCC O0/O2 agree" %
          len(ROWS))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
