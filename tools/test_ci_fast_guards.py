#!/usr/bin/env python3
"""Static, sub-minute checks for the scheduled CI wiring guards.

This test deliberately reads source files only. It must stay safe to run in
the fast job before a Lean build, simulator, or generated runner exists.
"""

import ast
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
CI_SCRIPT = ROOT / "tools" / "ci.sh"
PHASES = ROOT / "tools" / "ci_phases.tsv"
WORKFLOW = ROOT / ".github" / "workflows" / "ci.yml"
PROBE = ROOT / "harness" / "sv" / "xcelium_probe.py"
PINNED_CLANG_ACTION = ROOT / ".github" / "actions" / "pinned-clang" / "action.yml"


class CiFastGuardTests(unittest.TestCase):
    def test_guard_phase_is_registered_in_both_ci_lists(self):
        script = CI_SCRIPT.read_text(encoding="utf-8")
        phases = PHASES.read_text(encoding="utf-8")
        self.assertIn(
            'step  "ci-fast-guard-tests" python3 tools/test_ci_fast_guards.py',
            script,
        )
        self.assertIn("ci-fast-guard-tests\tfast\tinfra", phases)

    def test_long_job_builds_and_stamps_runner_before_python_harnesses(self):
        workflow = WORKFLOW.read_text(encoding="utf-8")
        build = workflow.index("name: Build Python runner and record source stamp")
        harness = workflow.index('name: "long: Python harnesses"')
        self.assertLess(build, harness)
        section = workflow[build:harness]
        self.assertIn("lake -q --log-level=error build leanmodels-run", section)
        self.assertIn("python3 tools/leanpy --stamp-after-build", section)

    def test_smoke_build_compiles_changed_library_modules_and_dependants(self):
        script = CI_SCRIPT.read_text(encoding="utf-8")
        workflow = WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("changed_library_targets", script)
        self.assertIn("CI_CHANGED_LEAN_TIMEOUT", script)
        self.assertIn("NOT BUILT (changed-module timeout)", script)
        smoke_start = workflow.index('name: "fast: cached Lean smoke"')
        infra_start = workflow.index('run: tools/ci.sh --fast --lane infra', smoke_start)
        smoke = workflow[smoke_start:infra_start]
        self.assertIn('${{ steps.base.outputs.changed }}', smoke)

    def test_notebook_step_installs_all_pinned_python_dependencies(self):
        workflow = WORKFLOW.read_text(encoding="utf-8")
        marker = "python3 -m pip install --user"
        start = workflow.index(marker)
        line = workflow[start:workflow.index("\n", start)]
        for package in ("nbformat", "nbclient", "jupyter-core", "ipykernel",
                        "python-dateutil"):
            with self.subTest(package=package):
                self.assertIn(package, line)

    def test_fast_workflow_exports_pinned_clang_before_infrastructure_phases(self):
        workflow = WORKFLOW.read_text(encoding="utf-8")
        fast = workflow[workflow.index("  fast:"):workflow.index("  target-groups:")]
        action = fast.index("uses: ./.github/actions/pinned-clang")
        infra = fast.index("run: tools/ci.sh --fast --lane infra")
        self.assertLess(action, infra)
        action_source = PINNED_CLANG_ACTION.read_text(encoding="utf-8")
        for variable in ("LEAN_C_CLANG", "LEAN_C_CLANGXX",
                         "LEAN_C_STRING_BYTES_PLUGIN",
                         "LEAN_C_FLOATING_BITS_PLUGIN",
                         "LEAN_C_RECORD_LAYOUT_PLUGIN",
                         "LEAN_C_STRUCTURED_TYPE_PLUGIN"):
            with self.subTest(variable=variable):
                self.assertIn(variable, action_source)

    def test_sv_representative_rows_remain_wired(self):
        script = CI_SCRIPT.read_text(encoding="utf-8")
        for row in ("preemptive_profile_blocking_refuse", "internal_clock_e"):
            with self.subTest(row=row):
                self.assertIn(row, script)
        self.assertIn('maybe "sv2-ecanon-schedule-battery"', script)
        self.assertIn("harness/sv/schedule_battery.json", script)

    def test_xcelium_probe_keeps_readiness_marker_and_timeout_path(self):
        probe = PROBE.read_text(encoding="utf-8")
        self.assertIn('SENTINEL = "LEAN_SURFACES_XCELIUM_READY"', probe)
        self.assertIn("process.communicate(timeout=timeout)", probe)
        self.assertIn("probe timed out", probe)

    def test_this_guard_has_no_process_or_shell_launch(self):
        tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
        imported = {
            alias.name.split(".", 1)[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.Import)
            for alias in node.names
        }
        imported.update(
            node.module.split(".", 1)[0]
            for node in ast.walk(tree)
            if isinstance(node, ast.ImportFrom) and node.module
        )
        self.assertNotIn("subprocess", imported)
        self.assertNotIn("os", imported)
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                self.assertNotIn(node.func.attr, {"system", "popen", "run"})


if __name__ == "__main__":
    unittest.main()
