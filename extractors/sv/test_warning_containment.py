"""Executable immediate-assertion warnings are outside the modeled output stream."""

import unittest

from test_syscall_quiet import lower, nodes


class WarningContainment(unittest.TestCase):
    def test_false_assertion_warning_is_named(self):
        design = lower('module top; initial assert (1\'b0) else $warning("WARN"); endmodule')
        self.assertIn("ImmediateAssertion:warning-action",
                      [node.get("sv_kind") for node in nodes(design)])

    def test_true_assertion_warning_branch_is_unreachable(self):
        design = lower('module top; initial assert (1) else $warning("WARN"); endmodule')
        self.assertFalse(any(node.get("sv_kind") == "ImmediateAssertion:warning-action"
                             for node in nodes(design)))
        self.assertTrue(any(node.get("kind") == "SysCall"
                            and node.get("name") == "$warning"
                            for node in nodes(design)))

    def test_literal_comparison_warning_branch_is_unreachable(self):
        design = lower('module top; initial assert (2 != 3) else $warning("WARN"); endmodule')
        self.assertFalse(any(node.get("sv_kind") == "ImmediateAssertion:warning-action"
                             for node in nodes(design)))

    def test_standalone_warning_remains_admitted(self):
        design = lower('module top; initial $warning("literal"); endmodule')
        self.assertTrue(any(node.get("kind") == "SysCall"
                            and node.get("name") == "$warning"
                            for node in nodes(design)))

    def test_no_internal_refusal_leaks(self):
        design = lower('module top; initial assert (1\'b0) else $warning("WARN"); endmodule')
        self.assertFalse(any(str(node.get("sv_kind", "")).startswith("ExtractorInternal:")
                             for node in nodes(design)))


if __name__ == "__main__":
    unittest.main()
