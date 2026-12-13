#!/usr/bin/env python3
"""Exercise the legacy command's sv-0.2 delegation boundary."""

import os
import json
from pathlib import Path
import shutil
import subprocess
import unittest


REPO = Path(__file__).resolve().parents[2]
ENVELOPE = (
    REPO
    / "Examples"
    / "system-verilog"
    / "sem2"
    / "issue13_schedule_status_e"
    / "staged.sv.json"
)
CASES = REPO / "harness" / "sv" / "cases2.json"


def lake_command():
    configured = os.environ.get("LAKE")
    if configured:
        return [configured]
    gate = os.environ.get("LEAN_GATE")
    if gate:
        return [gate, "lake"]
    installed = Path.home() / ".elan" / "bin" / "lake"
    if installed.exists():
        return [str(installed)]
    on_path = shutil.which("lake")
    if on_path:
        return [on_path]
    elan = shutil.which("elan")
    if elan:
        toolchain = (REPO / "lean-toolchain").read_text().strip()
        return [elan, "run", toolchain, "lake"]
    return ["lake"]


class LegacyRunnerRouting(unittest.TestCase):
    def test_sv02_envelope_uses_canonical_runner(self):
        environment = os.environ.copy()
        scratch = REPO / "tmp"
        scratch.mkdir(exist_ok=True)
        compact_envelope = scratch / "legacy-runner-compact.sv.json"
        compact_envelope.write_text(
            json.dumps(json.loads(ENVELOPE.read_text()), separators=(",", ":"))
        )
        environment["TMPDIR"] = str(scratch)
        result = subprocess.run(
            [
                *lake_command(),
                "env",
                "lean",
                "--run",
                "harness/sv/runner.lean",
                str(compact_envelope),
                str(CASES),
                "issue13_staged_e",
                "src",
            ],
            cwd=REPO,
            env=environment,
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("STATUS schedule independence: not established", result.stdout)
        self.assertIn("OBLIGATION Schedule:cross-step u", result.stdout)
        self.assertIn("CYCLE 0 q=1", result.stdout)


if __name__ == "__main__":
    unittest.main()
