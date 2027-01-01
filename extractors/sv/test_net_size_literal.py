"""IEEE 1800-2023 §§5.7.1, 6.24.1, 11.8.2. Size before mixed arithmetic."""
import unittest

from test_bit_queries import nodes, symbolic


class NetSizeLiteral(unittest.TestCase):
    def test_signed_literal_extension(self):
        # W=D=5, a=0: both simulators give 00001 for the subtraction
        # and 11001 for the addition. Losing the sign gives 10001,01001.
        for value, blocked in [("4'shf", True), ("4'sh9", True),
                               ("4'sbx101", True), ("4'sbz101", True),
                               ("4'sh7", False), ("4'hf", False), ("1", False)]:
            for expr in (f"a[D-1:0]-W'({value})", f"W'({value})+a[D-1:0]"):
                with self.subTest(expr=expr):
                    design = symbolic(
                        "module top #(parameter int W=5,D=5) "
                        "(input logic [15:0] a, output wire [D-1:0] q); "
                        f"wire [D-1:0] x={expr}; assign q=x; endmodule")
                    refused = [v for v in nodes(design) if v.get("sv_kind") ==
                               "ConversionExpression:parameter-dependent-width"]
                    casts = [v for v in nodes(design) if v.get("name") == "<size cast>"]
                    self.assertEqual((len(refused), len(casts)), (1, 0) if blocked else (0, 1))


if __name__ == "__main__":
    unittest.main()
