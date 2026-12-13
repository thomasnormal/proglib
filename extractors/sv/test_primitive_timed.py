"""Timed E admits only the exact scalar logic-primitive subset."""
import unittest

from test_bit_queries import lower
from test_elaborated_generate import walls


class TimedPrimitive(unittest.TestCase):
    def test_scalar_two_input_logic_primitive_is_source_shaped(self):
        for op in ("and", "or", "xor", "xnor", "nand", "nor"):
            with self.subTest(op=op):
                design = lower(
                    f"module top; wire y, a, b; {op} g(y, a, b); endmodule")
                self.assertFalse(walls(design))
                primitive = design["modules"][0]["primitives"][0]
                self.assertEqual(primitive["op"], op)
                self.assertEqual(primitive["target"]["name"], "y")
                self.assertEqual(
                    [value["name"] for value in primitive["inputs"]], ["a", "b"])

    def test_non_logic_or_non_scalar_primitives_remain_loud(self):
        for source in (
            "module top; wire y, a, b; buf g(y, a); endmodule",
            "module top; wire [1:0] y, a, b; and g(y, a, b); endmodule",
            "module top; wire y, a, b; and #1 g(y, a, b); endmodule",
        ):
            with self.subTest(source=source):
                self.assertIn("PrimitiveInstanceSymbol:PrimitiveInstance", walls(lower(source)))


if __name__ == "__main__":
    unittest.main()
