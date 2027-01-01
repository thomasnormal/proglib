"""Nested packed arrays lower as contiguous vectors with declared labels."""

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


def unsupported_nodes(value):
    found = []

    def walk(node):
        if isinstance(node, dict):
            if node.get("kind") == "Unsupported":
                found.append(node)
            for child in node.values():
                walk(child)
        elif isinstance(node, list):
            for child in node:
                walk(child)

    walk(value)
    return found


class PackedArrayMultidim(unittest.TestCase):
    def test_packed_geometry_stops_at_the_element_type(self):
        tree = SyntaxTree.fromText("""
            module top;
              typedef logic [0:2] slice_t;
              typedef slice_t [4:3] pair_t;
              typedef enum logic [1:0] {A, B} state_t;
              typedef struct packed {logic [1:0] x; logic y;} item_t;
              pair_t [-2:1] nested;
              slice_t memory [1:0];
              state_t [1:0] states;
              item_t [0:1] items;
              logic single_bit;
              logic signed [3:0] signed_vec;
              bit [2:0][1:0] bits;
              logic [2:0][1:0] matrix;
              logic [1:0][0:2] inner_up;
            endmodule
        """)
        comp = Compilation()
        comp.addSyntaxTree(tree)
        self.assertFalse(any(d.isError() for d in comp.getAllDiagnostics()))
        body = comp.getRoot().topInstances[0].body
        for name, labels, element, count, vector, width in (
                ("nested", [(-2, 1), (4, 3), (0, 2)], "ScalarType", 3, True, None),
                ("memory", [], "FixedSizeUnpackedArrayType", None, False, None),
                ("states", [(1, 0)], "EnumType", None, False, None),
                ("items", [(0, 1)], "PackedStructType", None, False, None),
                ("single_bit", [], "ScalarType", None, True, 1),
                ("signed_vec", [(3, 0)], "ScalarType", 1, True, None),
                ("bits", [(2, 0), (1, 0)], "ScalarType", None, False, None),
                ("inner_up", [(1, 0), (0, 2)], "ScalarType", 2, True, None),
                ("matrix", [(2, 0), (1, 0)], "ScalarType", 2, True, 6)):
            with self.subTest(name=name):
                t = body.lookupName(name).type
                layers, leaf = extract._packed_layers(t.canonicalType)
                self.assertEqual(type(leaf).__name__, element)
                dims = extract._resolved_packed_dims(layers)
                self.assertEqual([(d["msb"]["value"], d["lsb"]["value"]) for d in dims],
                                 labels)
                self.assertEqual(extract._sym_packed_dims_count(t), count)
                self.assertEqual(extract._sym_four_state_vector(t), vector)
                self.assertEqual(extract._multidim_width(t), width)
        self.assertEqual(extract.type_width(body.lookupName("signed_vec").type), (4, None))
        self.assertEqual(extract.type_width(body.lookupName("matrix").type), (None, "range"))

    def test_nested_canonical_array_uses_element_width_offsets(self):
        design = extract_source(
            "module top; logic [1:0][3:0] a; logic [3:0] out; "
            "assign out = a[1]; endmodule")
        process = design["modules"][0]["processes"][0]
        self.assertEqual(process["value"]["kind"], "SelectRead")
        self.assertEqual(process["value"]["index"]["bits"],
                         "00000000000000000000000000000100")
        self.assertFalse(unsupported_nodes(design))

    def test_upward_nested_array_normalizes_outer_and_inner_labels(self):
        design = extract_source(
            "module top; logic [0:1][0:3] a; logic out; "
            "assign out = a[0][0]; endmodule")
        process = design["modules"][0]["processes"][0]
        value = process["value"]
        self.assertEqual(value["kind"], "SelectRead")
        self.assertEqual(value["index"]["bits"],
                         "00000000000000000000000000000111")
        self.assertEqual(value["value"]["kind"], "Ident")
        self.assertFalse(unsupported_nodes(design))

    def test_nested_constant_scalar_write_flattens_to_root_vector(self):
        design = extract_source(
            "module top; logic [1:0][3:0] a; logic out; "
            "initial begin a[1][2] = 1'b1; out = a[1][2]; end endmodule")
        assignments = [node for node in design["modules"][0]["processes"][0]
                       ["body"]["stmts"] if node.get("kind") == "BlockingAssign"]
        self.assertEqual(assignments[0]["target"]["kind"], "SelectTarget")
        self.assertEqual(assignments[0]["target"]["index"]["bits"],
                         "00000000000000000000000000000110")
        self.assertEqual(assignments[1]["value"]["kind"], "SelectRead")
        self.assertEqual(assignments[1]["value"]["index"]["bits"],
                         "00000000000000000000000000000110")
        self.assertFalse(unsupported_nodes(design))

    def test_packed_enum_array_keeps_scalar_cells(self):
        design = extract_source(
            "module top; typedef enum bit [1:0] {A=2'd0, B=2'd1} E; "
            "E [3:0] states; logic [1:0] out; "
            "assign out = states[1]; endmodule")
        process = design["modules"][0]["processes"][0]
        value = process["value"]
        self.assertEqual(value["kind"], "Squash2")
        self.assertEqual(value["operand"]["kind"], "SelectRead")
        self.assertEqual(value["width"], 2)
        self.assertEqual(value["operand"]["index"]["bits"],
                         "00000000000000000000000000000010")
        self.assertFalse(unsupported_nodes(design))

    def test_dynamic_index_of_wide_packed_element_scales_offset(self):
        design = extract_source(
            "module top; logic [1:0][3:0] a; int i; logic [3:0] out; "
            "assign out = a[i]; endmodule")
        process = design["modules"][0]["processes"][0]
        self.assertEqual(process["kind"], "Assign")
        value = process["value"]
        self.assertEqual(value["kind"], "SelectRead")
        self.assertEqual(value["index"]["kind"], "Binary")
        self.assertEqual(value["index"]["op"], "*")
        # The scale literal is widened with the full arithmetic expression so
        # a narrow source index cannot truncate the packed element width.
        self.assertEqual(value["index"]["right"]["bits"],
                         "0000000000000000000000000000000100")

    def test_dynamic_index_of_wide_packed_element_write_scales_offset(self):
        design = extract_source(
            "module top; logic [1:0][3:0] a; int i; "
            "initial begin i = 1; a[i] = 4'hA; end endmodule")
        statements = design["modules"][0]["processes"][0]["body"]["stmts"]
        target = next(statement["target"] for statement in statements
                      if statement.get("kind") == "BlockingAssign"
                      and statement["target"].get("kind") == "SelectTarget")
        self.assertEqual(target["value"]["name"], "a")
        self.assertEqual(target["index"]["op"], "*")


if __name__ == "__main__":
    unittest.main()
