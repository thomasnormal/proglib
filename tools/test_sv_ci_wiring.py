#!/usr/bin/env python3
"""Check that the SV suite keeps a canonical-E harness invocation."""

from pathlib import Path
import re
import unittest


CI_SCRIPT = Path(__file__).resolve().with_name("ci.sh")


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


if __name__ == "__main__":
    unittest.main()

