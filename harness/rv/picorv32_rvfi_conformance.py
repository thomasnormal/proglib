#!/usr/bin/env python3
"""Feed the pinned PicoRV32 RVFI receipt to the shared Lean contract.

This file deliberately does no RVFI decoding, ISA decoding, platform-policy
checking, x/z resolution, or row classification. It only decompresses the
receipt and invokes ``harness/rv/picorv32_rvfi_conformance.lean``. The Lean
runner performs port ingestion through ``RvfiPorts.readBits`` and its
mask-aware reader, applies ``picorv32RvfiProfile``, calls the shared
``Fetched.decode`` and evaluates ``isaStepWith``.
"""

from __future__ import annotations

import argparse
import gzip
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DEFAULT_TRANSCRIPT = (
    ROOT / "Examples/system-verilog/cores/picorv32/rv32ui/simulator_rows.txt.gz"
)
LEAN_RUNNER = ROOT / "harness/rv/picorv32_rvfi_conformance.lean"
DEFAULT_SCRATCH = ROOT / ".lake" / "rvfi-tmp"


def run(transcript: Path) -> int:
    scratch = Path(os.environ.get("TMPDIR", str(DEFAULT_SCRATCH)))
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="picorv32-rvfi-", dir=scratch) as work:
        plain = Path(work) / "simulator_rows.txt"
        with gzip.open(transcript, "rb") as source, plain.open("wb") as target:
            shutil.copyfileobj(source, target)
        command = ["lake", "env", "lean", "--run", str(LEAN_RUNNER), str(plain)]
        completed = subprocess.run(command, cwd=ROOT, check=False)
        return completed.returncode


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("transcript", nargs="?", type=Path, default=DEFAULT_TRANSCRIPT)
    args = parser.parse_args()
    return run(args.transcript)


if __name__ == "__main__":
    sys.exit(main())
