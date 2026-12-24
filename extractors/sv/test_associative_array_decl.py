"""Associative-array declaration boundaries."""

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


class AssociativeArrayDeclarations(unittest.TestCase):
    def test_uninitialized_2state_associative_array_is_inert(self):
        design = lower(
            'module top; bit values[int]; initial $display("PASS"); endmodule')
        self.assertFalse(any(node.get("sv_kind") == "VariableSymbol:2state"
                             for node in nodes(design)))

    def test_initialized_associative_array_seeds_value_and_presence(self):
        design = lower(
            "module top; bit values[int] = '{1: 2}; initial $finish; endmodule")
        self.assertFalse(any(node.get("kind") == "Unsupported"
                             for node in nodes(design)))
        declarations = [node for node in nodes(design)
                        if node.get("kind") == "Var"]
        values = [node for node in declarations
                  if node.get("name") == "values[int:1]"]
        presence = [node for node in declarations
                    if node.get("name") == "$assoc:present:values[int:1]"]
        self.assertEqual(len(values), 1)
        self.assertEqual(values[0]["init"]["operand"]["bits"], "0")
        self.assertEqual(len(presence), 1)
        self.assertEqual(presence[0]["init"]["bits"], "1")

    def test_4state_associative_array_stays_loud(self):
        design = lower(
            'module top; logic values[int]; initial $finish; endmodule')
        self.assertIn("VariableSymbol:type",
                      [node.get("sv_kind") for node in nodes(design)])


if __name__ == "__main__":
    unittest.main()
