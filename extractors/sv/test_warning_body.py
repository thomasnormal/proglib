"""Severity-task diagnostics are loud when the envelope has no output channel."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


class WarningBody(unittest.TestCase):
    def test_warning_is_named_refusal(self):
        source = """
module top;
  initial begin
    $warning(\"WARN\");
    $finish;
  end
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path))
            design = json.loads(output_path.read_text())["design"]

        refusals = []

        def visit(node):
            if isinstance(node, dict):
                if node.get("kind") == "Unsupported":
                    refusals.append(node.get("sv_kind"))
                for value in node.values():
                    visit(value)
            elif isinstance(node, list):
                for value in node:
                    visit(value)

        visit(design)
        self.assertIn("SysCall:$warning", refusals)
        self.assertFalse(any(value and value.startswith("ExtractorInternal:")
                             for value in refusals))


if __name__ == "__main__":
    unittest.main()
