"""Finite literal string-key associative arrays use flat scalar cells."""

import unittest

from pyslang.ast import Compilation
from pyslang.syntax import SyntaxTree

import extract


def extract_source(source):
    tree = SyntaxTree.fromText(source)
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    extract._SOURCE_BYTES = source.encode()
    return extract.convert_design(tree.sourceManager, compilation)


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


class AssocStringCells(unittest.TestCase):
    def test_declared_default_is_carried_into_absent_literal_cell(self):
        design = extract_source(
            "module top; int score[string] = '{default: 5}; "
            'initial begin $display("%0d", score["missing"]); end endmodule')
        module = design["modules"][0]
        values = [decl for decl in module["decls"]
                  if decl.get("name") == "score[string:6d697373696e67]"]
        self.assertEqual(len(values), 1)
        self.assertEqual(values[0]["init"]["operand"]["bits"], "00000000000000000000000000000101")
        self.assertFalse(any(node.get("sv_kind") == "AssociativeArray:state"
                             for node in nodes(design)))

    def test_default_conversion_and_history_are_carried(self):
        design = extract_source(
            "module top; logic signed [3:0] narrow[string] = '{default: -2}; "
            'int data[string] = \'{default: 5}; initial begin '
            'if (data["missing"] == 5 && data.num() == 0) $display("D"); '
            'data["missing"] = 9; data.delete("missing"); '
            'if (!data.exists("missing") && data["missing"] == 5 && '
            'data.num() == 0 && narrow["missing"] == -2) $display("PASS"); '
            'end endmodule')
        module = design["modules"][0]
        narrow = [decl for decl in module["decls"]
                  if decl.get("name") == "narrow[string:6d697373696e67]"][0]
        self.assertEqual(narrow["init"]["kind"], "SignedResize")
        self.assertEqual(narrow["init"]["operand"]["operand"]["bits"],
                         "00000000000000000000000000000010")
        self.assertEqual(sum(node.get("associative_delete_lowered", False)
                             for node in nodes(design)), 1)
        self.assertEqual(sum(node.get("assoc_exists", False)
                             for node in nodes(design)), 1)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_keyed_initializer_and_default_seed_presence(self):
        design = extract_source(
            'module top; logic signed [3:0] score[string] = '
            '\'{"seed": 3, default: -2}; initial begin '
            'if (score.exists("seed") && score.num() == 1 && '
            'score["seed"] == 3 && score["missing"] == -2) '
            '$display("PASS"); score.delete("seed"); '
            'if (!score.exists("seed") && score.num() == 0 && '
            'score["seed"] == -2) $display("PASS2"); end endmodule')
        module = design["modules"][0]
        presence = [decl for decl in module["decls"]
                    if decl.get("assoc_presence")]
        self.assertEqual(len(presence), 2)
        self.assertEqual(sum(decl["init"]["bits"] == "1" for decl in presence), 1)
        self.assertEqual(sum(node.get("associative_delete_lowered", False)
                             for node in nodes(design)), 1)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_initializer_form_outside_flat_state_is_named(self):
        design = extract_source(
            "module top; int score[string] = '{5, 6}; "
            'initial $display("%0d", score["a"]); endmodule')
        refusals = [node for node in nodes(design)
                    if node.get("kind") == "Unsupported"]
        self.assertTrue(any(node.get("sv_kind") == "AssociativeArray:state"
                            for node in refusals))

    def test_literal_bound_key_is_admitted(self):
        design = extract_source(
            'module top; initial begin int score[string]; '
            'string key = "beta"; score[key] = 15; '
            'if (score[key] == 15) $display("PASS"); end endmodule')
        self.assertFalse(any(node.get("sv_kind") ==
                             "AssignmentExpression:target"
                             for node in nodes(design)))

    def test_rebound_key_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[string]; '
            'string key = "beta"; key = "gamma"; score[key] = 15; '
            'end endmodule')
        self.assertIn("AssignmentExpression:target",
                      [node.get("sv_kind") for node in nodes(design)])

    def test_literal_keys_flatten_static_cells_and_reads(self):
        design = extract_source(
            'module top; initial begin int score[string]; '
            'score["alice"] = 95; score[""] = 7; '
            'if (score["alice"] === 95 && score[""] === 7) '
            '$display("PASS"); end endmodule')
        module = design["modules"][0]
        self.assertEqual([decl["kind"] for decl in module["decls"]],
                         ["Var", "Var", "Var", "Var"])
        self.assertEqual(sum(decl.get("assoc_presence", False)
                             for decl in module["decls"]), 2)
        names = [decl["name"] for decl in module["decls"]]
        self.assertTrue(any("string:616c696365" in name for name in names))
        self.assertTrue(any(name.endswith("[string:]") for name in names))
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") == "AssignmentExpression:target"
                             for node in module["processes"]))

    def test_dynamic_key_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[string]; string key; '
            'key = "alice"; score[key] = 95; end endmodule')
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") == "AssignmentExpression:target"
                            for node in design["modules"][0]["processes"][0]["body"]["stmts"]))

    def test_whole_array_use_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[string]; '
            'score = score; end endmodule')
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") == "AssignmentExpression:target"
                            for node in design["modules"][0]["processes"][0]["body"]["stmts"]))

    def test_num_and_size_replay_literal_key_presence(self):
        design = extract_source(
            'module top; int score[string]; initial begin '
            'if (score.num() !== 0 || score.size() !== 0) $display("FAIL"); '
            'score["a"] = 1; score["b"] = 2; score["a"] = 3; '
            'if (score.num() == 2 && score.size() == 2) $display("PASS"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_num_and_size_replay_compound_key_writes(self):
        design = extract_source(
            'module top; initial begin int score[string]; '
            'string key = "beta"; score["alpha"] = 3; score[key] = 10; '
            'score[key] += 5; score["alpha"] <<= 2; '
            'if (score.num() == 2 && score.size() == 2 && '
            'score["alpha"] == 12 && score[key] == 15) $display("PASS"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_dynamic_count_history_stays_loud(self):
        design = extract_source(
            'module top; int score[string]; string key; initial begin '
            'score[key] = 1; if (score.num() == 1) $display("PASS"); '
            'end endmodule')
        self.assertTrue(any(node.get("sv_kind") == "AssignmentExpression:target"
                            for node in nodes(design)
                            if node.get("kind") == "Unsupported"))

    def test_literal_key_delete_updates_presence_value_and_count(self):
        design = extract_source(
            'module top; int score[string]; initial begin '
            'score["a"] = 1; score["b"] = 2; score.delete("a"); '
            'if (score.num() == 1 && !score.exists("a") && '
            'score.exists("b") && score["a"] == 0) $display("PASS"); '
            'score.delete(); if (score.size() == 0 && score["b"] == 0) '
            '$display("PASS2"); end endmodule')
        self.assertEqual(sum(node.get("associative_delete_lowered", False)
                             for node in nodes(design)), 2)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_dynamic_or_controlled_delete_stays_loud(self):
        for source in (
                'module top; int score[string]; string key; initial begin '
                'score["a"] = 1; score.delete(key); end endmodule',
                'module top; int score[string]; initial begin '
                'score["a"] = 1; if (1) score.delete("a"); end endmodule'):
            with self.subTest(source=source):
                design = extract_source(source)
                self.assertTrue(any(node.get("sv_kind") ==
                                    "ExpressionStatement:CallExpression"
                                    for node in nodes(design)
                                    if node.get("kind") == "Unsupported"))


if __name__ == "__main__":
    unittest.main()
