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


class FopenModes(unittest.TestCase):
    def test_binary_mode_is_not_folded_to_invalid_zero(self):
        design = lower(
            'module top; integer fd; '
            'initial fd = $fopen("neutral.bin", "wb"); endmodule')
        self.assertFalse(any(node.get("fopen_invalid_mode")
                             for node in nodes(design)))
        self.assertTrue(any(node.get("sv_kind") == "CallExpression"
                            for node in nodes(design)))


if __name__ == "__main__":
    unittest.main()
