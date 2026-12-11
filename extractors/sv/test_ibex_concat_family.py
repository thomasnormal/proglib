"""Ibex rows for parser-native SVA concatenation forms."""
import unittest

from test_bit_queries import nodes
from test_division import symbolic


def properties(design):
    return [n for n in nodes(design) if n.get("kind") == "SvaProperty"]


class IbexConcatFamily(unittest.TestCase):
    def test_onehot0_concatenation_keeps_source_order(self):
        design = symbolic(
            "module divider(input logic clk, input logic a,b,c,d); "
            "assert property (@(posedge clk) $onehot0({a,b,c,d})); "
            "endmodule"
        )
        prop, = properties(design)
        test = prop["ast"]["property"]["body"]["test"]
        self.assertEqual(test["kind"], "SvaOneHot0")
        self.assertEqual(test["expr"]["kind"], "Concat")
        self.assertEqual([p["name"] for p in test["expr"]["parts"]],
                         ["a", "b", "c", "d"])

    def test_onehot0_multiple_concatenation_keeps_replication(self):
        design = symbolic(
            "module divider(input logic clk, input logic a,b); "
            "assert property (@(posedge clk) $onehot0({2{a,b}})); "
            "endmodule"
        )
        prop, = properties(design)
        expr = prop["ast"]["property"]["body"]["test"]["expr"]
        self.assertEqual(expr["kind"], "Repl")
        self.assertEqual(expr["count"], {"kind": "Int", "value": 2})
        self.assertEqual([p["name"] for p in expr["operand"]["parts"]],
                         ["a", "b"])


if __name__ == "__main__":
    unittest.main()
