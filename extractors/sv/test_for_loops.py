"""Procedural counted-loop admission for symbolic E envelopes."""
import json
from pathlib import Path
import tempfile
import unittest

import extract


class ProceduralForLoops(unittest.TestCase):
    def _extract_loop(self, condition):
        source = f"""
module top(input logic [31:0] src, output logic [31:0] dst);
  always_comb begin
    for (int unsigned i = 0; {condition}; i++) begin
      dst[0] = src[0];
    end
  end
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path),
                                     retain_loops=True)
            return json.loads(output_path.read_text())["design"]

    def test_unsigned_iterator_against_nonnegative_literal_is_retained(self):
        source = """
module top(input logic [31:0] src, output logic [31:0] dst);
  always_comb begin
    for (int unsigned i = 0; i < 32; i++) begin
      dst[i] = src[31-i];
    end
  end
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path),
                                     retain_loops=True)
            design = json.loads(output_path.read_text())["design"]
        body = design["modules"][0]["processes"][0]["body"]
        loop = body["stmts"][0]
        self.assertEqual(loop["kind"], "For")
        self.assertTrue(loop["symbolic_for_retained"])
        self.assertEqual(loop["iterator"], "i")
        self.assertNotEqual(loop["body"]["kind"], "Unsupported")

    def test_unsigned_iterator_rejects_bound_that_wraps_after_increment(self):
        design = self._extract_loop("i < 64'sd4294967296")
        statements = design["modules"][0]["processes"][0]["body"]["stmts"][0]["stmts"]
        loop = statements[1]
        self.assertEqual(loop["kind"], "Unsupported")
        self.assertEqual(loop["sv_kind"], "ForLoopStatement")

    def test_unsigned_iterator_rejects_less_equal_bound_that_wraps_after_increment(self):
        design = self._extract_loop("i <= 64'sd4294967295")
        statements = design["modules"][0]["processes"][0]["body"]["stmts"][0]["stmts"]
        loop = statements[1]
        self.assertEqual(loop["kind"], "Unsupported")
        self.assertEqual(loop["sv_kind"], "ForLoopStatement")

    def test_unsigned_iterator_retains_nonwrapping_less_equal(self):
        design = self._extract_loop("i <= 64'sd4294967294")
        loop = design["modules"][0]["processes"][0]["body"]["stmts"][0]
        self.assertEqual(loop["kind"], "For")
        self.assertTrue(loop["symbolic_for_retained"])

    def test_unsigned_iterator_rejects_negative_signed_less_equal_bound(self):
        design = self._extract_loop("i <= -64'sd1")
        statements = design["modules"][0]["processes"][0]["body"]["stmts"][0]["stmts"]
        loop = statements[1]
        self.assertEqual(loop["kind"], "Unsupported")
        self.assertEqual(loop["sv_kind"], "ForLoopStatement")


if __name__ == "__main__":
    unittest.main()
