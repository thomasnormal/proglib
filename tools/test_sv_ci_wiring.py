#!/usr/bin/env python3
"""Check that the SV suite keeps a canonical-E harness invocation."""

from pathlib import Path
import re
import unittest


CI_SCRIPT = Path(__file__).resolve().with_name("ci.sh")
CI_WORKFLOW = CI_SCRIPT.parents[1] / ".github" / "workflows" / "ci.yml"


class SvCiWiringTests(unittest.TestCase):
    def test_library_build_phase_covers_all_sv_modules(self):
        source = CI_SCRIPT.read_text(encoding="utf-8")
        self.assertIn(
            'maybe_lean "sv-library-build" LeanModels/Sv/Kernel/NdSound.lean',
            source,
        )
        self.assertIn("tools/sv_library_build_modules.txt", source)

    def test_harness_phases_build_their_lean_prerequisites(self):
        source = CI_SCRIPT.read_text(encoding="utf-8")
        expected = {
            "spice-dram-bank-256x32-adversarial": "LeanModels.Spice.DramBank256x32",
            "spice-dram-sense-adversarial": "LeanModels.Spice.DramDifferentialSense",
            "circuit-equation-provenance": "LeanModels.Circuit.Surface",
        }
        for phase, module in expected.items():
            with self.subTest(phase=phase):
                self.assertIn(f'maybe_lean "{phase}"', source)
                self.assertIn(
                    f"lake -q --log-level=error build {module}",
                    source,
                )

    def test_python_axiom_census_builds_modules_on_github_runners(self):
        source = CI_SCRIPT.read_text(encoding="utf-8")
        self.assertIn('if [ "${GITHUB_ACTIONS:-}" = "true" ]; then', source)
        self.assertIn('lake -q --log-level=error build "${mods[@]}"', source)

    def test_scheduled_long_job_builds_and_stamps_python_runner(self):
        source = CI_WORKFLOW.read_text(encoding="utf-8")
        build = source.index("name: Build Python runner and record source stamp")
        harness = source.index('name: "long: Python harnesses"')
        self.assertLess(build, harness)
        section = source[build:harness]
        self.assertIn("lake -q --log-level=error build leanmodels-run", section)
        self.assertIn("python3 tools/leanpy --stamp-after-build", section)

    def test_scheduled_group_upload_keeps_target_logs_on_failure(self):
        source = CI_WORKFLOW.read_text(encoding="utf-8")
        group = source[source.index("  group-build:"):source.index("  long:")]
        self.assertIn("--log-dir .ci/group/${{ matrix.id }}.targets", group)
        upload = group[group.index("      - name: Upload target group result"):]
        self.assertIn("if: always()", upload)
        self.assertIn("path: .ci/group", upload)

    def test_canonical_e_backend_is_run_by_the_sv2_suite(self):
        source = CI_SCRIPT.read_text(encoding="utf-8")
        match = re.search(
            r'maybe "sv2-ecanon-harness"(?P<body>.*?)(?=\n  maybe |\nelse\n)',
            source,
            re.DOTALL,
        )
        self.assertIsNotNone(match, "the SV2 suite must define a canonical-E row")
        invocation = match.group(0)
        self.assertIn("--backend ecanon", invocation)
        self.assertIn("--no-xcheck", invocation)
        self.assertIn("--case event_control_repro_ecanon", invocation)
        self.assertIn("--case o3_param_f3", invocation)
        self.assertIn("--case o3_lparam_f3", invocation)
        self.assertIn("--case o3_gen_f3", invocation)

    def test_lean_backed_harnesses_build_their_imports_first(self):
        source = CI_SCRIPT.read_text(encoding="utf-8")
        self.assertIn(
            'lake -q --log-level=error build "${mods[@]}" || return',
            source,
        )
        self.assertIn(
            "lake -q --log-level=error build LeanModels.Spice.DramBank256x32",
            source,
        )
        self.assertIn(
            "lake -q --log-level=error build LeanModels.Spice.DramDifferentialSense",
            source,
        )
        self.assertIn(
            'maybe_lean "circuit-equation-provenance"',
            source,
        )
        self.assertIn(
            "lake -q --log-level=error build LeanModels.Circuit.Surface",
            source,
        )

    def test_legacy_sv_harness_builds_every_direct_runner_import(self):
        source = (CI_SCRIPT.parent / ".." / "harness" / "sv" / "diff_test.py").resolve().read_text()
        self.assertIn('"lake", "build", *SV_LEAN_TARGETS', source)
        for module in ("LeanModels.Sv.ClockGuard0", "LeanModels.Sv.PreemptGuard2"):
            with self.subTest(module=module):
                self.assertIn(f'"{module}"', source)
        self.assertNotIn('"lake", "env", "lean", "-o"', source)


if __name__ == "__main__":
    unittest.main()

