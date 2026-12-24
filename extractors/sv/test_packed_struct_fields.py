"""Direct integral packed-struct field windows reuse vector state."""
import unittest

from pyslang.ast import Compilation
from pyslang.syntax import SyntaxTree

import extract


def extract_source(source):
    tree = SyntaxTree.fromText(source)
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()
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


class PackedStructFields(unittest.TestCase):
    def test_direct_field_read_write_is_a_window(self):
        design = extract_source(
            "module top; typedef struct packed { logic [3:0] hi; logic [3:0] lo;} T; "
            "T value; initial begin value.hi = 4'ha; "
            "if (value.hi === 4'ha) $display(\"PASS\"); end endmodule")
        targets = [node for node in nodes(design)
                   if node.get("kind") == "SelectTarget"]
        reads = [node for node in nodes(design)
                 if node.get("kind") == "SelectRead"]
        self.assertEqual(len(targets), 1)
        self.assertEqual(len(reads), 1)
        self.assertEqual(targets[0]["width"], 4)
        self.assertEqual(targets[0]["index"]["bits"], "0" * 29 + "100")

    def test_nested_member_chain_is_one_window(self):
        design = extract_source(
            "module top; typedef struct packed { logic [3:0] hi;} T; "
            "typedef struct packed { T inner;} U; U value; "
            "initial begin value.inner.hi = 4'ha; "
            "if (value.inner.hi === 4'ha) $display(\"PASS\"); end endmodule")
        targets = [node for node in nodes(design)
                   if node.get("kind") == "SelectTarget"]
        reads = [node for node in nodes(design)
                 if node.get("kind") == "SelectRead"]
        self.assertEqual(len(targets), 1)
        self.assertEqual(len(reads), 1)
        self.assertEqual(targets[0]["value"]["name"], "value")
        self.assertEqual(targets[0]["index"]["bits"], "0" * 32)
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))

    def test_packed_array_element_member_uses_select_window(self):
        design = extract_source(
            "module top; typedef struct packed { logic [3:0] hi; "
            "logic [3:0] lo;} T; T [3:0] value; "
            "initial begin value[0].hi = 4'ha; "
            "if (value[0].hi === 4'ha) $display(\"PASS\"); end endmodule")
        selects = [node for node in nodes(design)
                   if node.get("kind") in ("ArraySel", "SelectTarget", "SelectRead")]
        self.assertEqual(len(selects), 2)
        self.assertTrue(all(node.get("name", node.get("value", {}).get("name")) == "value"
                            for node in selects))
        self.assertTrue(all(node["width"] == 4 for node in selects))

    def test_packed_array_dynamic_element_member_stays_loud(self):
        design = extract_source(
            "module top(input logic [1:0] index); "
            "typedef struct packed { logic [3:0] hi; logic [3:0] lo;} T; "
            "T [3:0] value; initial value[index].hi = 4'ha; endmodule")
        self.assertTrue(any(node.get("kind") == "Unsupported"
                            and node.get("sv_kind") == "AssignmentExpression:target"
                            for node in nodes(design)))

    def test_unpacked_struct_array_dynamic_member_dispatches_cells(self):
        design = extract_source(
            "module top; typedef struct packed { logic [3:0] hi; "
            "logic [1:0] lo; } T; T value [0:1]; integer index; "
            "initial value[index].lo = 2'b11; endmodule")
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") == "AssignmentExpression:target"
                             for node in nodes(design)))
        branches = [node for node in nodes(design) if node.get("kind") == "If"]
        self.assertEqual(len(branches), 2)
        targets = [node for node in nodes(design)
                   if node.get("kind") == "SelectTarget"]
        self.assertEqual(len(targets), 2)
        self.assertEqual({target["value"]["name"] for target in targets},
                         {"value[0]", "value[1]"})
        self.assertTrue(all(target["width"] == 2 for target in targets))
        self.assertTrue(all(target["index"]["bits"] == "0" * 32
                            for target in targets))

    def test_unpacked_union_array_dynamic_member_dispatches_cells(self):
        design = extract_source(
            "module top; typedef union packed { logic [7:0] raw; "
            "logic [7:0] word; } U; U value [0:1]; integer index; "
            "initial value[index].word = 8'ha5; endmodule")
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") == "AssignmentExpression:target"
                             for node in nodes(design)))
        targets = [node for node in nodes(design)
                   if node.get("kind") == "SelectTarget"]
        self.assertEqual(len(targets), 2)
        self.assertTrue(all(target["width"] == 8 for target in targets))
        self.assertTrue(all(target["index"]["bits"] == "0" * 32
                            for target in targets))

    def test_unpacked_struct_array_dynamic_member_effects_stay_loud(self):
        for statement in (
                "value[index].lo = $urandom();",
                "value[index].lo[0] = 1'b1;"):
            with self.subTest(statement=statement):
                design = extract_source(
                    "module top; typedef struct packed { logic [3:0] hi; "
                    "logic [1:0] lo; } T; T value [0:1]; integer index; "
                    "initial " + statement + " endmodule")
                self.assertTrue(any(node.get("kind") == "Unsupported"
                                    and node.get("sv_kind") == "AssignmentExpression:target"
                                    for node in nodes(design)))

    def test_unpacked_struct_array_dynamic_member_accepts_index_expressions(self):
        for statement in (
                "value[index++].lo = 2'b11;",
                "value[index+1].lo = 2'b11;",
                "value[index-1].lo = 2'b11;"):
            with self.subTest(statement=statement):
                design = extract_source(
                    "module top; typedef struct packed { logic [3:0] hi; "
                    "logic [1:0] lo; } T; T value [0:1]; integer index; "
                    "initial " + statement + " endmodule")
                self.assertFalse(any(node.get("kind") == "Unsupported"
                                     and node.get("sv_kind") == "AssignmentExpression:target"
                                     for node in nodes(design)))
                self.assertEqual(sum(node.get("kind") == "SelectTarget"
                                     for node in nodes(design)), 2)

    def test_unpacked_struct_array_dynamic_member_accepts_x_index(self):
        design = extract_source(
            "module top(input logic [1:0] index); "
            "typedef struct packed { logic [3:0] hi; logic [1:0] lo;} T; "
            "T value [0:1]; initial value[index+1].lo = 2'b11; endmodule")
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             and node.get("sv_kind") == "AssignmentExpression:target"
                             for node in nodes(design)))


if __name__ == "__main__":
    unittest.main()
