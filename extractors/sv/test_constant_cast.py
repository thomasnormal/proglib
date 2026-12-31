"""Symbolic constant-context checks for explicit casts.

The arithmetic enum case uses the same explicit ``Resize`` node as the
ordinary package-enum cast.  A compound expression outside the admitted
arithmetic tier remains a loud ``ConversionExpression:Explicit`` refusal.
"""
import json
import tempfile
import unittest
from pathlib import Path

import extract


def extract_symbolic(source):
    with tempfile.TemporaryDirectory() as directory:
        src = Path(directory) / "fixture.sv"
        src.write_text(source)
        out = Path(directory) / "fixture.sv.json"
        extract.process_symbolic("top", [str(src)], [], str(out))
        return json.loads(out.read_text())


def localparam(env, name):
    return next(param for param in env["design"]["modules"][0]["params"]
                if param["name"] == name)


SOURCE = """
package p;
  typedef enum logic [7:0] { OP_A = 8'h10, OP_B = 8'h13 } op_e;
endpackage
module top(input logic [3:0] i, output logic o);
  localparam bit [3:0] direct = 4'(p::OP_B);
  localparam bit [3:0] arithmetic = 4'(p::OP_B - p::OP_A);
  assign o = (i == direct) || (i == arithmetic);
endmodule
"""


class ExplicitConstantCast(unittest.TestCase):
    def test_direct_and_arithmetic_enum_casts_use_resize(self):
        env = extract_symbolic(SOURCE)
        direct = localparam(env, "direct")["expr"]
        arithmetic = localparam(env, "arithmetic")["expr"]
        self.assertEqual(direct["kind"], "Squash2")
        self.assertEqual(direct["operand"]["kind"], "Resize")
        self.assertEqual(direct["operand"]["width"], 4)
        self.assertEqual(direct["operand"]["operand"]["kind"], "EnumRef")
        self.assertEqual(arithmetic["kind"], "Squash2")
        resize = arithmetic["operand"]
        self.assertEqual((resize["kind"], resize["width"]), ("Resize", 4))
        self.assertEqual(resize["operand"]["kind"], "Binary")
        self.assertEqual(resize["operand"]["op"], "-")

    def test_non_arithmetic_enum_compound_cast_stays_refused(self):
        source = SOURCE.replace(
            "localparam bit [3:0] arithmetic = 4'(p::OP_B - p::OP_A);",
            "localparam bit [3:0] arithmetic = 4'({p::OP_B, p::OP_A});")
        expr = localparam(extract_symbolic(source), "arithmetic")["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_xz_literal_arithmetic_stays_refused(self):
        source = SOURCE.replace(
            "localparam bit [3:0] arithmetic = 4'(p::OP_B - p::OP_A);",
            "localparam bit [3:0] arithmetic = 4'(p::OP_B + 4'bx);")
        expr = localparam(extract_symbolic(source), "arithmetic")["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_xz_enum_member_arithmetic_stays_refused(self):
        source = SOURCE.replace(
            "typedef enum logic [7:0] { OP_A = 8'h10, OP_B = 8'h13 } op_e;",
            "typedef enum logic [7:0] { OP_X = 8'hxx, OP_Z = 8'hzz, "
            "OP_A = 8'h10, OP_B = 8'h13 } op_e;")
        source = source.replace(
            "localparam bit [3:0] arithmetic = 4'(p::OP_B - p::OP_A);",
            "localparam bit [3:0] arithmetic = 4'(p::OP_X - p::OP_A);")
        expr = localparam(extract_symbolic(source), "arithmetic")["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

        source = source.replace("p::OP_X", "p::OP_Z")
        expr = localparam(extract_symbolic(source), "arithmetic")["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")


if __name__ == "__main__":
    unittest.main()
