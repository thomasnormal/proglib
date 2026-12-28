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


class PackedSelectBounds(unittest.TestCase):
    def test_ascending_range_and_constant_oob_read(self):
        design = lower(
            'module top; logic [0:3] value; logic out; '
            'initial begin value = 4\'b1010; out = value[4]; end endmodule')
        reads = [node for node in nodes(design)
                 if node.get("packed_array_oob_read")]
        self.assertEqual(len(reads), 1)
        self.assertEqual(reads[0]["kind"], "Literal")
        self.assertEqual(reads[0]["bits"], "x")

    def test_two_state_packed_oob_read_squashes_at_expression_boundary(self):
        # A bit-typed source cannot carry x.  The out-of-range x from the
        # packed-read rule is converted at the source expression boundary,
        # so a logic destination receives 0 rather than x.
        design = lower(
            'module top; bit [3:0] value; logic out; '
            "initial begin value = 4'b1010; out = value[5]; end")
        assigns = [node for node in nodes(design)
                   if node.get("kind") == "BlockingAssign"
                   and node.get("target", {}).get("name") == "out"]
        self.assertEqual(len(assigns), 1)
        value = assigns[0]["value"]
        self.assertEqual(value.get("kind"), "Squash2")
        self.assertTrue(value.get("operand", {}).get("packed_array_oob_read"))

    def test_dynamic_packed_index_remains_source_shaped(self):
        design = lower(
            'module top; logic [3:0] value; integer index; logic out; '
            'initial begin out = value[index]; end endmodule')
        self.assertFalse(any(node.get("packed_array_oob_read")
                             for node in nodes(design)))


if __name__ == "__main__":
    unittest.main()
