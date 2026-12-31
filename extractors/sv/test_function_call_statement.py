"""Source-shaped function-call statements stay explicit in symbolic envelopes."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


class FunctionCallStatement(unittest.TestCase):
    def test_retained_package_function_call_keeps_qualified_name(self):
        source = """
package p;
  function automatic int fact(input int n);
    if (n <= 1) return 1;
    return n * fact(n - 1);
  endfunction
  localparam int RESULT = fact(5);
endpackage
module top(output logic [31:0] y);
  assign y = p::RESULT;
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path))
            design = json.loads(output_path.read_text())["design"]

        function = design["modules"][0]["package_params"][0]["default"]
        calls = []

        def visit(node):
            if isinstance(node, dict):
                if node.get("kind") == "FunctionCall":
                    calls.append(node)
                for value in node.values():
                    visit(value)
            elif isinstance(node, list):
                for value in node:
                    visit(value)

        visit(function)
        self.assertEqual(function.get("name"), "p::fact")

    def test_constant_function_unpacked_formal_keeps_aggregate_elements(self):
        source = """
package p;
  localparam int N = 2;
  localparam bit [7:0] ROM[N] = '{8'h10, 8'h00};
  function automatic bit check(input bit [7:0] values[N]);
    bit ok;
    ok = 1'b1;
    for (int i = 0; i < N; i++) begin
      if (values[i] == 0) ok = 1'b0;
    end
    return ok;
  endfunction
  localparam bit RESULT = check(ROM);
endpackage
module top #(parameter bit P = p::RESULT)
    (input logic a, output logic y);
  assign y = P ? a : 1'b0;
endmodule
"""
        with tempfile.TemporaryDirectory() as directory:
            source_path = Path(directory) / "top.sv"
            output_path = Path(directory) / "top.json"
            source_path.write_text(source)
            extract.process_symbolic("top", [str(source_path)], [], str(output_path))
            design = json.loads(output_path.read_text())["design"]

        function = design["modules"][0]["functions"][0]
        formal = function["formals"][0]
        self.assertEqual(formal["name"], "values")
        self.assertTrue(formal.get("unpacked"))
        nodes = []

        def visit(node):
            if isinstance(node, dict):
                nodes.append(node)
                for value in node.values():
                    visit(value)
            elif isinstance(node, list):
                for value in node:
                    visit(value)

        visit(function)
        self.assertTrue(any(node.get("kind") == "ArraySel"
                            and node.get("name") == "values"
                            for node in nodes))
        self.assertFalse(any(node.get("kind") == "PackageAggElem"
                             and node.get("name") == "values"
                             for node in nodes))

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
