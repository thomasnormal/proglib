"""Finite literal integral-key associative arrays use flat scalar cells."""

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


class AssocIntegralCells(unittest.TestCase):
    def test_literal_bound_key_is_admitted(self):
        design = extract_source(
            'module top; initial begin int score[int]; '
            'int key = 7; score[key] = 15; '
            'if (score[key] == 15) $display("PASS"); end endmodule')
        self.assertFalse(any(node.get("sv_kind") ==
                             "AssignmentExpression:target"
                             for node in nodes(design)))

    def test_rebound_key_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[int]; '
            'int key = 7; key = 8; score[key] = 15; '
            'end endmodule')
        self.assertIn("AssignmentExpression:target",
                      [node.get("sv_kind") for node in nodes(design)])

    def test_literal_keys_flatten_static_cells_and_reads(self):
        design = extract_source(
            'module top; initial begin logic [7:0] score[int]; '
            'score[-1] = 8\'h5a; score[2] = 8\'hA5; '
            'if (score[-1] === 8\'h5a && score[2] === 8\'hA5) '
            '$display("PASS"); end endmodule')
        module = design["modules"][0]
        self.assertEqual([decl["kind"] for decl in module["decls"]],
                         ["Var", "Var", "Var", "Var"])
        self.assertEqual(sum(decl.get("assoc_presence", False)
                             for decl in module["decls"]), 2)
        names = [decl["name"] for decl in module["decls"]]
        self.assertTrue(any("[int:-1]" in name for name in names))
        self.assertTrue(any("[int:2]" in name for name in names))
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") == "AssignmentExpression:target"
                             for node in module["processes"]))

    def test_dynamic_key_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[int]; int key; '
            'key = 1; score[key] = 95; end endmodule')
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") == "AssignmentExpression:target"
                            for node in design["modules"][0]["processes"][0]["body"]["stmts"]))

    def test_whole_array_use_stays_loud(self):
        design = extract_source(
            'module top; initial begin int score[int]; '
            'score = score; end endmodule')
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") == "AssignmentExpression:target"
                            for node in design["modules"][0]["processes"][0]["body"]["stmts"]))

    def test_num_and_size_replay_literal_key_presence(self):
        design = extract_source(
            'module top; int score[int]; initial begin '
            'score[1] = 1; score[2] = 2; score[1] = 3; '
            'if (score.num() == 2 && score.size() == 2) $display("PASS"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_module_scope_uninitialized_two_state_array_keeps_observed_cells(self):
        design = extract_source(
            'module top; int score[int]; initial begin '
            'if (score[7] != 0) $display("FAIL0"); '
            'score[7] = 42; score[-2] = 9; '
            'if (score[7] == 42 && score.num() == 2 && score.exists(-2)) '
            '$display("PASS"); end endmodule')
        module = design["modules"][0]
        names = [decl["name"] for decl in module["decls"]]
        self.assertTrue(any("[int:7]" in name for name in names))
        self.assertTrue(any("[int:-2]" in name for name in names))
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_declaration_pattern_seeds_value_and_presence(self):
        design = extract_source(
            "module top; int score[int] = '{3: 9, default: 42}; "
            "initial begin if (score.exists(7) || score[7] != 42) "
            "$display(\"FAIL\"); end endmodule")
        decls = design["modules"][0]["decls"]
        values = {d["name"]: d for d in decls if not d.get("assoc_presence")}
        presence = {d["name"]: d for d in decls if d.get("assoc_presence")}
        self.assertEqual(values["score[int:3]"]["init"]["operand"]["bits"],
                         "00000000000000000000000000001001")
        self.assertEqual(values["score[int:7]"]["init"]["operand"]["bits"],
                         "00000000000000000000000000101010")
        self.assertEqual(presence["$assoc:present:score[int:3]"]["init"]["bits"], "1")
        self.assertEqual(presence["$assoc:present:score[int:7]"]["init"]["bits"], "0")

    def test_default_only_declaration_seeds_reads_without_presence(self):
        design = extract_source(
            "module top; int score[int] = '{default: 42}; "
            "initial begin if (score.exists(7) || score[7] != 42) "
            "$display(\"FAIL\"); end endmodule")
        decls = design["modules"][0]["decls"]
        values = {d["name"]: d for d in decls if not d.get("assoc_presence")}
        presence = {d["name"]: d for d in decls if d.get("assoc_presence")}
        self.assertEqual(values["score[int:7]"]["init"]["operand"]["bits"],
                         "00000000000000000000000000101010")
        self.assertEqual(presence["$assoc:present:score[int:7]"]["init"]["bits"], "0")

    def test_declared_default_is_restored_after_delete(self):
        design = extract_source(
            "module top; int score[int] = '{default: 42}; "
            "initial begin score[7] = 9; score.delete(7); "
            "if (!score.exists(7) && score.num() == 0 && score[7] == 42) "
            "$display(\"PASS\"); end endmodule")
        self.assertEqual(sum(node.get("associative_delete_lowered", False)
                             for node in nodes(design)), 1)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_duplicate_keyed_initializer_stays_loud(self):
        design = extract_source(
            "module top; int score[int] = '{3: 9, 3: 42, default: 7}; "
            "initial begin if (score[3] != 42) $display(\"FAIL\"); "
            "end endmodule")
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            for node in nodes(design)))

    def test_duplicate_default_initializer_stays_loud(self):
        design = extract_source(
            "module top; int score[int] = '{default: 7, default: 42}; "
            "initial score[3] = 1; endmodule")
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            for node in nodes(design)))

    def test_effectful_declaration_pattern_stays_loud(self):
        design = extract_source(
            "module top; int score[int] = '{3: $urandom, default: 42}; "
            "initial score[3] = 1; endmodule")
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            for node in nodes(design)))

    def test_num_and_size_replay_compound_key_writes(self):
        design = extract_source(
            'module top; int score[int]; initial begin '
            'score[1] = 3; score[2] = 10; score[2] += 5; score[1] <<= 2; '
            'if (score.num() == 2 && score.size() == 2 && '
            'score[1] == 12 && score[2] == 15) $display("PASS"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_system_size_replays_finite_history(self):
        design = extract_source(
            'module top; initial begin int score[int]; '
            'if ($size(score) != 0) $display("FAIL0"); '
            'score[1] = 3; score[2] = 10; score[2] += 5; '
            'if ($size(score) == 2 && score[2] == 15) $display("PASS"); '
            'score.delete(1); if ($size(score) == 1) $display("PASS2"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_system_bounds_replay_finite_history(self):
        design = extract_source(
            'module top; initial begin int score[int]; '
            'score[-3] = 11; score[7] = 22; score[2] = 33; '
            'if ($left(score) == 0 && $low(score) == -3 && '
            '$high(score) == 7 && $right(score) == 2147483647 && '
            '$increment(score) == -1) $display("PASS"); '
            'end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_system_empty_low_high_are_unknown(self):
        design = extract_source(
            'module top; int score[int]; logic [31:0] lo, hi; '
            'initial begin lo = $low(score); hi = $high(score); '
            'if ($isunknown(lo) && $isunknown(hi) && $size(score) == 0) '
            '$display("PASS"); end endmodule')
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_literal_key_delete_updates_presence_value_and_count(self):
        design = extract_source(
            'module top; int score[int]; initial begin '
            'score[1] = 10; score[2] = 20; score.delete(1); '
            'if (score.num() == 1 && !score.exists(1) && score.exists(2) && '
            'score[1] == 0) $display("PASS"); score.delete(); '
            'if (score.size() == 0 && score[2] == 0) $display("PASS2"); '
            'end endmodule')
        self.assertEqual(sum(node.get("associative_delete_lowered", False)
                             for node in nodes(design)), 2)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_dynamic_delete_stays_loud(self):
        design = extract_source(
            'module top; int score[int]; int key; initial begin '
            'score[1] = 10; score.delete(key); end endmodule')
        self.assertTrue(any(node.get("sv_kind") ==
                            "ExpressionStatement:CallExpression"
                            for node in nodes(design)
                            if node.get("kind") == "Unsupported"))

    def test_discarded_literal_exists_call_is_admitted(self):
        design = extract_source(
            'module top; int score[int]; initial begin '
            'score[1] = 10; score.exists(1); end endmodule')
        self.assertTrue(any(node.get("associative_exists_statement")
                            for node in nodes(design)))
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") ==
                             "ExpressionStatement:CallExpression"
                             for node in nodes(design)))

    def test_discarded_dynamic_exists_call_stays_loud(self):
        design = extract_source(
            'module top; int score[int]; int key; initial begin '
            'score.exists(key); end endmodule')
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") ==
                            "ExpressionStatement:CallExpression"
                            for node in nodes(design)))


if __name__ == "__main__":
    unittest.main()
