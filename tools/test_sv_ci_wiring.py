#!/usr/bin/env python3
"""Check that the SV suite keeps a canonical-E harness invocation."""

from pathlib import Path
import re
import unittest


CI_SCRIPT = Path(__file__).resolve().with_name("ci.sh")


class SvCiWiringTests(unittest.TestCase):
    def test_workflow_does_not_install_unpinned_system_icarus(self):
        source = Path(__file__).resolve().parents[1] / ".github" / "workflows" / "ci.yml"
        text = source.read_text(encoding="utf-8")
        self.assertNotRegex(text, r"apt-get install[^\n]*\biverilog\b")

    def test_workflow_builds_and_exports_the_pinned_icarus_pair(self):
        source = Path(__file__).resolve().parents[1] / ".github" / "workflows" / "ci.yml"
        text = source.read_text(encoding="utf-8")
        self.assertIn("Restore pinned Icarus Verilog 13.0", text)
        self.assertIn("iverilog-s20250103-82ee4f6cd665af6fc81c94594a89635bb1427346", text)
        self.assertIn("82ee4f6cd665af6fc81c94594a89635bb1427346.tar.gz", text)
        self.assertIn("fdcaee0bdef97e5be8c1fe3e1b53d7c92c82bce7391dadf5746a272ede2dee2f", text)
        self.assertIn("SV_IVERILOG=$GITHUB_WORKSPACE/.ci/iverilog/bin/iverilog", text)
        self.assertIn("SV_VVP=$GITHUB_WORKSPACE/.ci/iverilog/bin/vvp", text)
        self.assertIn("Icarus Verilog version 13.0 (devel) (s20250103)", text)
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

