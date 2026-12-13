#!/usr/bin/env python3
"""Exercise source-shaped scalar logic primitives in the timed runner."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from harness.sv.test_legacy_runner import lake_command


REPO = Path(__file__).resolve().parents[2]


class TimedPrimitiveBridge(unittest.TestCase):
    def test_scalar_logic_primitive_reaches_timed_semantics(self):
        ops = ("and", "or", "xor", "xnor", "nand", "nor")
        envelope = {
            "schema_version": "sv-0.1",
            "language": "systemverilog",
            "design": {"modules": [{
                "kind": "Module", "name": "gate_bridge",
                "ports": [
                    {"kind": "Port", "name": "a", "dir": "in", "width": 1},
                    {"kind": "Port", "name": "b", "dir": "in", "width": 1},
                    *[{"kind": "Port", "name": f"y_{op}", "dir": "out", "width": 1}
                      for op in ops],
                ],
                "decls": [], "processes": [],
                "primitives": [{
                    "kind": "Primitive", "name": f"g_{op}", "op": op,
                    "target": {"kind": "Ident", "name": f"y_{op}"},
                    "inputs": [
                        {"kind": "Ident", "name": "a"},
                        {"kind": "Ident", "name": "b"},
                    ],
                } for op in ops],
                "others": [],
            }], "others": []},
        }
        cases = {"fuel": 100, "cases": [{
            "name": "gate_bridge_case", "example": "gate_bridge",
            "signals": [f"y_{op}" for op in ops],
            "stimulus": [
                {"a": "0", "b": "1"}, {"a": "1", "b": "1"},
                {"a": "x", "b": "1"}, {"a": "z", "b": "1"},
            ],
        }]}
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            env_path, cases_path = root / "gate.sv.json", root / "cases.json"
            env_path.write_text(json.dumps(envelope))
            cases_path.write_text(json.dumps(cases))
            result = subprocess.run(
                [*lake_command(), "env", "lean", "--run", "harness/sv/runner.lean",
                 str(env_path), str(cases_path), "gate_bridge_case", "src"],
                cwd=REPO, capture_output=True, text=True, timeout=180, check=False,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual([line.strip() for line in result.stdout.splitlines()], [
            "CYCLE 0 y_and=0 y_or=1 y_xor=1 y_xnor=0 y_nand=1 y_nor=0",
            "CYCLE 1 y_and=1 y_or=1 y_xor=0 y_xnor=1 y_nand=0 y_nor=0",
            "CYCLE 2 y_and=x y_or=1 y_xor=x y_xnor=x y_nand=x y_nor=0",
            "CYCLE 3 y_and=x y_or=1 y_xor=x y_xnor=x y_nand=x y_nor=0",
        ])
