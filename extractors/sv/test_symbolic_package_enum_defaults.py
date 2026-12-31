"""Package enum metadata in sv-0.2 parameter defaults."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


class SymbolicPackageEnumDefaults(unittest.TestCase):
    def test_scalar_package_enum_keeps_empty_packed_shape(self):
        source = (
            "package p; typedef enum logic {IDLE=1'b0, RUN=1'b1} state_t; "
            "endpackage module top(input p::state_t state, output logic y); "
            "always_comb y = (state == p::IDLE); endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        enum = module["types"][0]
        self.assertEqual(enum["name"], "state_t")
        self.assertEqual(enum["base_width"], {
            "kind": "PackedType", "packed": [], "resolved": 1})

    def test_integer_enum_keeps_fixed_predefined_width(self):
        source = (
            "package p; typedef enum integer {IDLE=0, RUN=1} state_t; "
            "endpackage module top #(parameter p::state_t S = p::IDLE) "
            "(output logic y); always_comb y = (S == p::IDLE); endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        enum = module["types"][0]
        self.assertEqual(enum["base_width"], {
            "kind": "PackedType",
            "packed": [{
                "msb": {"kind": "Int", "span": None,
                        "value": 31, "resolved_width": None},
                "lsb": {"kind": "Int", "span": None,
                        "value": 0, "resolved_width": None},
            }],
            "resolved": 32,
        })

    def test_qualified_enum_default_stays_source_shaped(self):
        source = (
            "package p; typedef enum logic [1:0] {IDLE=0, RUN=1} state_t; "
            "endpackage module top #(parameter p::state_t S = p::RUN) ("
            "input logic [1:0] a, output logic [1:0] y); "
            "always_comb if (a == S) y = p::RUN; else y = p::IDLE; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        param = module["params"][0]
        self.assertEqual(param["type"]["kind"], "TypeRef")
        self.assertEqual(param["type"]["from_package"], "p")
        self.assertEqual(param["default"]["kind"], "EnumRef")
        self.assertEqual(param["default"]["from_package"], "p")
        self.assertEqual(param["default"]["member"], "RUN")
        self.assertEqual([(t["name"], t["from_package"])
                          for t in module["types"]], [("state_t", "p")])
        self.assertFalse(any(n.get("kind") == "Unsupported"
                             for n in module["processes"]))

    def test_package_enum_alias_recovers_fixed_packed_shape(self):
        source = (
            "package p; typedef logic [3:0] mask_t; "
            "typedef enum mask_t {CLR=4'h1, SET=4'h2} action_t; "
            "endpackage module top(input p::action_t action, output logic y); "
            "always_comb y = (action == p::CLR); endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        enum = next(t for t in module["types"] if t["name"] == "action_t")
        self.assertEqual(enum["base_width"]["packed"][0]["msb"]["value"], 3)
        self.assertEqual(enum["base_width"]["packed"][0]["lsb"]["value"], 0)
        self.assertEqual(enum["base_width"]["resolved"], 4)

    def test_known_two_state_package_enum_cast_is_admitted(self):
        source = (
            "package p; typedef enum bit [1:0] {A=2'b01} state_t; "
            "endpackage module top(output logic [3:0] y); "
            "localparam int unsigned K = int'(p::A); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Resize")
        self.assertEqual(expr["operand"]["kind"], "EnumRef")
        self.assertNotEqual(expr["kind"], "Unsupported")

    def test_known_four_state_package_enum_cast_is_admitted(self):
        source = (
            "package p; typedef enum logic [1:0] {A=2'b01} state_t; "
            "endpackage module top(output logic [3:0] y); "
            "localparam int unsigned K = int'(p::A); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Resize")
        self.assertEqual(expr["operand"]["kind"], "EnumRef")
        self.assertNotEqual(expr["kind"], "Unsupported")

    def test_compound_package_enum_casts_preserve_base_boundary(self):
        source = (
            "package p; typedef enum logic [2:0] {A=3'b001, B=3'b010} et; "
            "endpackage module top(output logic [7:0] direct, add, cat, sub, "
            "shift, cmp, cond); "
            "localparam logic [7:0] d = int'(p::A); "
            "localparam logic [7:0] a = int'(p::A + 1); "
            "localparam logic [7:0] c = int'({1'b0, p::A}); "
            "localparam logic [7:0] s = int'(p::A - 1); "
            "localparam logic [7:0] h = int'(p::A << 1); "
            "localparam logic [7:0] q = int'(p::A == 3'd5); "
            "localparam logic [7:0] k = int'((p::A == 3'd5) ? p::A : 3'd0); "
            "assign direct=d; assign add=a; assign cat=c; assign sub=s; "
            "assign shift=h; assign cmp=q; assign cond=k; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        params = {param["name"]: param["expr"] for param in module["params"]}
        self.assertEqual(params["d"]["kind"], "Resize")
        self.assertEqual(params["d"]["operand"]["kind"], "Resize")
        self.assertEqual(params["d"]["operand"]["operand"]["kind"], "EnumRef")
        for name in ("a", "s"):
            self.assertEqual(params[name]["kind"], "Resize")
            self.assertEqual(params[name]["operand"]["kind"], "Resize")
            self.assertEqual(params[name]["operand"]["operand"]["kind"], "Binary")
        for name in ("c", "h", "q", "k"):
            self.assertEqual(params[name]["kind"], "Unsupported")
            self.assertEqual(params[name]["sv_kind"], "ConversionExpression:Explicit")

    def test_four_state_package_enum_variable_casts_remain_loud(self):
        source = (
            "package p; typedef enum logic [1:0] {A=2'b01, B=2'b10} state_t; "
            "endpackage module top(input p::state_t v, "
            "output logic [31:0] y, output logic [0:0] n, "
            "output logic [7:0] w); "
            "assign y = int'(v); assign n = 1'(v); assign w = 8'(v); "
            "endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        values = [process["value"] for process in module["processes"]]
        self.assertEqual(
            [value["kind"] for value in values],
            ["Unsupported", "Unsupported", "Unsupported"],
        )
        self.assertTrue(all(
            value["sv_kind"] == "ConversionExpression:Explicit"
            for value in values
        ))

    def test_signed_package_enum_cast_remains_loud(self):
        source = (
            "package p; typedef enum logic signed [2:0] {NEG=-3, POS=2} state_t; "
            "endpackage module top(output logic [31:0] y); "
            "localparam int K = int'(p::NEG); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_signed_package_enum_fixed_packed_target_remains_loud(self):
        source = (
            "package p; typedef enum logic signed [2:0] {NEG=-3, POS=2} state_t; "
            "endpackage module top(output logic [7:0] y); "
            "localparam logic [7:0] K = int'(p::NEG); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_package_enum_cast_to_enum_target_remains_loud(self):
        source = (
            "package p; typedef enum bit [1:0] {A=2'b01} state_t; "
            "typedef enum bit [3:0] {B=4'b0010} target_t; "
            "endpackage module top(output logic [3:0] y); "
            "localparam p::target_t K = p::target_t'(p::A); "
            "assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_unknown_package_enum_member_cast_remains_loud(self):
        source = (
            "package p; typedef enum logic [1:0] {A=2'bx1} state_t; "
            "endpackage module top(output logic [3:0] y); "
            "localparam int K = int'(p::A); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_unknown_package_enum_member_fixed_packed_target_remains_loud(self):
        source = (
            "package p; typedef enum logic [1:0] {A=2'bx1} state_t; "
            "endpackage module top(output logic [3:0] y); "
            "localparam logic [3:0] K = int'(p::A); assign y = K; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        expr = module["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Unsupported")
        self.assertEqual(expr["sv_kind"], "ConversionExpression:Explicit")

    def test_parameterized_module_scalar_enum_keeps_fixed_shape(self):
        source = (
            "module top #(parameter int N = 4)(input logic x, output logic y); "
            "typedef enum logic {OFF=1'b0, ON=1'b1} state_t; state_t s; "
            "always_comb y = (s == ON) ^ x; endmodule"
        )
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "top.sv"
            out = Path(directory) / "top.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]

        enum = next(t for t in module["types"] if t["name"] == "state_t")
        self.assertEqual(enum["base_width"], {
            "kind": "PackedType", "packed": [], "resolved": 1})


if __name__ == "__main__":
    unittest.main()
