import unittest

from pyslang.ast import Compilation
from pyslang.syntax import SyntaxTree

import extract


def lower(source):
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


class SignedPackedElements(unittest.TestCase):
    def test_outer_array_is_unsigned_at_alias_boundary(self):
        design = lower(
            'module top; typedef logic signed [1:0] elem_t; '
            'elem_t [1:0] packed_value; logic signed [5:0] result; '
            'initial result = packed_value; endmodule')
        decls = design["modules"][0]["decls"]
        packed_value = next(decl for decl in decls if decl["name"] == "packed_value")
        result = next(decl for decl in decls if decl["name"] == "result")
        self.assertNotIn("signed", packed_value)
        self.assertTrue(result["signed"])

    def test_assignment_uses_unsigned_array_extension(self):
        design = lower(
            'module top; typedef logic signed [1:0] elem_t; '
            'elem_t [1:0] packed_value; logic signed [5:0] result; '
            'initial result = packed_value; endmodule')
        assignments = [node for node in nodes(design)
                       if node.get("kind") == "BlockingAssign"]
        self.assertEqual(len(assignments), 1)
        self.assertEqual(assignments[0]["value"]["kind"], "Resize")

    def test_explicitly_signed_vector_stays_signed(self):
        design = lower(
            'module top; logic signed [3:0] source; '
            'logic signed [5:0] result; initial result = source; endmodule')
        assignments = [node for node in nodes(design)
                       if node.get("kind") == "BlockingAssign"]
        self.assertEqual(assignments[0]["value"]["kind"], "SignedResize")


if __name__ == "__main__":
    unittest.main()
