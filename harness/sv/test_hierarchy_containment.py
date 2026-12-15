#!/usr/bin/env python3
"""Pin the E hierarchy boundary for unconnected input nets."""

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]


def lake_command():
    gate = os.environ.get("LEAN_GATE")
    if gate:
        return [gate, "lake"]
    configured = os.environ.get("LAKE")
    if configured:
        return [configured]
    installed = Path.home() / ".elan" / "bin" / "lake"
    if installed.exists():
        return [str(installed)]
    return [shutil.which("lake") or "lake"]


class HierarchyContainment(unittest.TestCase):
    def test_unconnected_net_input_refuses_before_child_execution(self):
        source = """
module hierarchy_net_child(input wire a, output wire y);
  assign y = a;
endmodule
module hierarchy_net_top(input wire in, output wire y, output logic dummy);
  hierarchy_net_child u(.a(), .y(y));
  always @* dummy = in;
endmodule
"""
        cases = {"fuel": 100, "cases": [{
            "name": "unconnected_net", "signals": ["y"],
            "stimulus": [{"in": "0"}]
        }]}
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            source_path = root / "hierarchy_net.sv"
            envelope_path = root / "hierarchy_net.sv.json"
            cases_path = root / "cases.json"
            source_path.write_text(source)
            cases_path.write_text(json.dumps(cases))
            extract = subprocess.run(
                ["python3", "extractors/sv/extract.py", "--top",
                 "hierarchy_net_top", "-o", str(envelope_path), str(source_path)],
                cwd=REPO, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(extract.returncode, 0, extract.stderr)
            result = subprocess.run(
                [*lake_command(), "env", "lean", "--run", "harness/sv/runner_e0.lean",
                 str(envelope_path), str(cases_path), "unconnected_net", "src"],
                cwd=REPO, capture_output=True, text=True, timeout=180, check=False,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            "PortConnection:unconnected-net-input", result.stdout + result.stderr
        )

    def test_child_output_initializer_is_preserved(self):
        source = """
module hierarchy_init_child(output logic q = 1'b0);
endmodule
module hierarchy_init_top(output logic q);
  hierarchy_init_child u(.q(q));
endmodule
"""
        cases = {"fuel": 100, "cases": [{"name": "initializer", "signals": ["q"], "stimulus": [{}]}]}
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            source_path = root / "hierarchy_init.sv"
            envelope_path = root / "hierarchy_init.sv.json"
            cases_path = root / "cases.json"
            source_path.write_text(source)
            cases_path.write_text(json.dumps(cases))
            extract = subprocess.run(
                ["python3", "extractors/sv/extract.py", "--top",
                 "hierarchy_init_top", "-o", str(envelope_path), str(source_path)],
                cwd=REPO, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(extract.returncode, 0, extract.stderr)
            result = subprocess.run(
                [*lake_command(), "env", "lean", "--run", "harness/sv/runner_e0.lean",
                 str(envelope_path), str(cases_path), "initializer", "src"],
                cwd=REPO, capture_output=True, text=True, timeout=180, check=False,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("CYCLE 0 q=0", result.stdout)

    def test_unconnected_variable_input_refuses_before_child_execution(self):
        source = """
module hierarchy_logic_child(input logic a, output logic y);
  assign y = a;
endmodule
module hierarchy_logic_top(output logic y);
  hierarchy_logic_child u(.a(), .y(y));
endmodule
"""
        cases = {"fuel": 100, "cases": [{"name": "unconnected_logic", "signals": ["y"], "stimulus": [{}]}]}
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            source_path = root / "hierarchy_logic.sv"
            envelope_path = root / "hierarchy_logic.sv.json"
            cases_path = root / "cases.json"
            source_path.write_text(source)
            cases_path.write_text(json.dumps(cases))
            extract = subprocess.run(
                ["python3", "extractors/sv/extract.py", "--top",
                 "hierarchy_logic_top", "-o", str(envelope_path), str(source_path)],
                cwd=REPO, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(extract.returncode, 0, extract.stderr)
            result = subprocess.run(
                [*lake_command(), "env", "lean", "--run", "harness/sv/runner_e0.lean",
                 str(envelope_path), str(cases_path), "unconnected_logic", "src"],
                cwd=REPO, capture_output=True, text=True, timeout=180, check=False,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            "PortConnection:unconnected-net-input", result.stdout + result.stderr
        )


if __name__ == "__main__":
    unittest.main()
