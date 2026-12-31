"""Source-shaped function-call statements stay explicit in symbolic envelopes."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


class FunctionCallStatement(unittest.TestCase):
    def test_complete_procedural_body_has_no_expression_placeholder(self):
        source = """
module top(input logic [3:0] a, output logic [3:0] y);
  function automatic logic [3:0] step(input logic [3:0] value);
    begin
      step = value;
      step = step + 4'd1;
    end
  endfunction
  assign y = step(a);
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path),
                                     retain_proc_rewrites=True)
            design = json.loads(output_path.read_text())["design"]

        function = design["modules"][0]["functions"][0]
        self.assertNotIn("body", function)
        self.assertTrue(function.get("stmts"))
        assignment = design["modules"][0]["processes"][0]
        self.assertEqual(assignment["kind"], "Assign")
        self.assertEqual(assignment["value"]["kind"], "FunctionCall")

    def test_statement_list_with_unsupported_child_refuses_function(self):
        source = """
module top(input logic a, output logic y);
  function automatic logic step(input logic value);
    begin
      step = value;
      $display("function statement is outside the retained body tier");
    end
  endfunction
  assign y = step(a);
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path),
                                     retain_proc_rewrites=True)
            design = json.loads(output_path.read_text())["design"]

        module = design["modules"][0]
        self.assertFalse(module.get("functions"))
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

        visit(module.get("others", []))
        self.assertIn("SubroutineSymbol:body", refusals)

    def test_side_effecting_call_is_a_named_refusal(self):
        source = """
module top(input logic src, output logic dst);
  logic state;
  function automatic logic helper(input logic value);
    state = value;
    return value;
  endfunction
  always_comb begin
    helper(src);
    dst = state;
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
        self.assertIn("ExpressionStatement:CallExpression", refusals)


if __name__ == "__main__":
    unittest.main()
