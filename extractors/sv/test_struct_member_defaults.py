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


class StructMemberDefaults(unittest.TestCase):
    def test_member_initializer_survives_flattening(self):
        design = lower(
            'module top; typedef struct { integer a = 5; integer b; } pair_t; '
            'pair_t value; initial $display("%0d %0d", value.a, value.b); endmodule')
        fields = design["modules"][0]["decls"]
        self.assertEqual([field["name"] for field in fields], ["value.a", "value.b"])
        self.assertEqual(fields[0]["init"]["bits"],
                         "00000000000000000000000000000101")
        self.assertIsNone(fields[1]["init"])


if __name__ == "__main__":
    unittest.main()
