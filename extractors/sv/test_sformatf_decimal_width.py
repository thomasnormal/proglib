"""Source-string replay preserves decimal `$sformatf` field width."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


class SformatfDecimalWidth(unittest.TestCase):
    def test_decimal_width_is_replayed_for_string_target(self):
        source = """
module top;
  string text;
  initial begin
    text = $sformatf("%d", 8'd7);
    $display("<%s>", text);
    text = $sformatf("%0d", 8'd7);
    $display("<%s>", text);
    text = $sformatf("%d", 8'shF9);
    $display("<%s>", text);
    text = $sformatf("%0d", 8'shF9);
    $display("<%s>", text);
    text = $sformatf("%d", 1'sd0);
    $display("<%s>", text);
    text = $sformatf("%d", signed'(4'd7));
    $display("<%s>", text);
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

        statements = design["modules"][0]["processes"][0]["body"]["stmts"]
        self.assertEqual(statements[1]["args"][0]["bits"], "001000000010000000110111")
        self.assertEqual(statements[3]["args"][0]["bits"], "00110111")
        self.assertEqual(statements[5]["args"][0]["bits"], "00100000001000000010110100110111")
        self.assertEqual(statements[7]["args"][0]["bits"], "0010110100110111")
        self.assertEqual(statements[9]["args"][0]["bits"], "00110000")
        self.assertEqual(statements[11]["args"][0]["bits"],
                         "0010000000110111")
        self.assertFalse(any(
            node.get("sv_kind", "").startswith("ExtractorInternal:")
            for node in _walk(design)
            if node.get("kind") == "Unsupported"))


def _walk(node):
    if isinstance(node, dict):
        yield node
        for value in node.values():
            yield from _walk(value)
    elif isinstance(node, list):
        for value in node:
            yield from _walk(value)


if __name__ == "__main__":
    unittest.main()
