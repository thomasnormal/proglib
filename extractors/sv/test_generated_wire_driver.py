"""IEEE 1800-2023 §§6.6, 10.3 and 27.4, generated wire drivers."""
import unittest

from test_bit_queries import nodes, symbolic


class GeneratedWireDriver(unittest.TestCase):
    def test_declaration_assignment_needs_driver(self):
        for head in ("for (genvar i=0;i<1;i++)", "if (1)"):
            for value in ("a", "4'b1xz0"):
                with self.subTest(head=head, value=value):
                    env = symbolic("module top(input logic [3:0] a, output wire [3:0] q);"
                                   f"{head} begin : g wire [3:0] w = {value}; "
                                   "assign q = w; end endmodule")
                    marker, = [n for n in nodes(env) if n.get("sv_kind") == "NetSymbol:net-z"]
                    self.assertNotIn("metadata", marker)

    def test_separate_generated_driver_retained(self):
        env = symbolic("module top(input logic [3:0] a, output wire [3:0] q);"
                       "for (genvar i=0;i<1;i++) begin : g "
                       "wire [3:0] w; assign w=a; assign q=w; end endmodule")
        marker, = [n for n in nodes(env) if n.get("sv_kind") == "NetSymbol:net-z"]
        self.assertEqual(marker["metadata"]["name"], "w")
        self.assertEqual(len(marker["metadata"]["driver_records"]), 1)

    def test_flat_wire_unchanged(self):
        env = symbolic("module top(input logic a, output logic q);"
                       "wire w = a; assign q=w; endmodule")
        self.assertFalse(any(n.get("sv_kind") == "NetSymbol:net-z" for n in nodes(env)))
