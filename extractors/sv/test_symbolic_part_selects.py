"""Indexed part-selects in sv-0.2 symbolic mode.

`x[b +: w]` / `x[b -: w]` (and `x[hi:lo]`) whose base or bounds are
elaboration-time constants over parameters and genvars are `ArraySel` nodes
with symbolic labels (Lean resolves them per parameter point, out-of-range
bits included). A RUN-TIME base (one that reads a signal, IEEE 1800-2023
11.5.1) is an `ArraySel` too, on a 1-D vector with either declared range
direction, in READ positions only; its base is an ordinary value expression.
A signed run-time base is refused with its own kind.
"""
import json
import tempfile
import unittest
from pathlib import Path

import extract


def strip(node):
    if isinstance(node, dict):
        return {key: strip(value) for key, value in node.items()
                if key not in ("span", "resolved_width", "width")}
    if isinstance(node, list):
        return [strip(value) for value in node]
    return node


def kinds(node, found=None):
    found = [] if found is None else found
    if isinstance(node, dict):
        if "kind" in node:
            found.append(node["kind"])
        for value in node.values():
            kinds(value, found)
    elif isinstance(node, list):
        for value in node:
            kinds(value, found)
    return found


def sv_kinds(node, found=None):
    found = [] if found is None else found
    if isinstance(node, dict):
        if node.get("kind") == "Unsupported":
            found.append(node.get("sv_kind"))
        for value in node.values():
            sv_kinds(value, found)
    elif isinstance(node, list):
        for value in node:
            sv_kinds(value, found)
    return found


class SymbolicPartSelects(unittest.TestCase):
    def extract(self, source):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "fixture.sv"
            out = Path(directory) / "fixture.sv.json"
            src.write_text(source)
            extract.process_symbolic("top", [str(src)], [], str(out))
            return json.loads(out.read_text())["design"]["modules"][0]

    def test_flat_cell_simple_ranges_keep_symbolic_labels_and_literal_offsets(self):
        for bounds, expr, fixed in (("8:1", "P+1:P", "5:4"), ("1:8", "P:P+1", "4:5")):
            with self.subTest(bounds=bounds):
                module = self.extract(
                    "module top #(parameter int P=2)(input wire [7:0] a,"
                    " output wire [1:0] y, z);"
                    f" wire [{bounds}] m [0:0]; assign m[0]=a;"
                    f" assign y=m[0][{expr}]; assign z=m[0][{fixed}]; endmodule")
                symbolic, literal = (strip(p["value"]) for p in module["processes"][1:])
                self.assertEqual(symbolic["kind"], "ArraySel")
                self.assertEqual(symbolic["name"], "m[0]")
                self.assertEqual(symbolic["indices"], [])
                self.assertEqual(symbolic["part"]["mode"], "range")
                self.assertIn("ParamRef", kinds(symbolic["part"]))
                self.assertEqual(literal["kind"], "PartSel")
                self.assertEqual((literal["msb"]["value"], literal["lsb"]["value"]), (4, 3))

    def test_parameter_bases_on_targets_and_reads(self):
        module = self.extract(
            "module top #(parameter int N = 4, parameter int W = 3)"
            " (input logic [N*W-1:0] a, output logic [N*W-1:0] y,"
            " output logic [N-1:0] z); genvar i;"
            " for (i = 0; i < N; i++) begin : g"
            " assign y[i*W +: W] = a[(N-1-i)*W +: W]; end"
            " assign z = a[(N-1)*W+N-1 -: N]; endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        cell = strip(module["generates"][0]["body"][0])
        self.assertEqual(cell["target"]["kind"], "ArraySel")
        self.assertEqual(cell["target"]["part"]["mode"], "up")
        self.assertEqual(cell["target"]["part"]["right"],
                         {"kind": "ParamRef", "name": "W"})
        self.assertEqual(cell["value"]["kind"], "ArraySel")
        value = strip(module["processes"][0]["value"])
        self.assertEqual(value["kind"], "ArraySel")
        self.assertEqual(value["part"]["mode"], "down")
        self.assertEqual(value["part"]["right"], {"kind": "ParamRef", "name": "N"})

    def test_generated_static_window_on_signed_input_is_source_shaped(self):
        module = self.extract(
            "module top #(parameter int W = 2)"
            " (input logic signed [7:0] source, output logic [3:0] out);"
            " generate for (genvar c = 0; c < 2; c++) begin : g"
            " assign out[c*W +: W] = source[c*W +: W];"
            " end endgenerate endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        cells = module["generates"][0]["body"]
        for cell in cells:
            value = strip(cell["value"])
            self.assertEqual(value["kind"], "ArraySel")
            self.assertEqual(value["name"], "source")
            self.assertEqual(value["indices"], [])
            self.assertEqual(value["part"]["mode"], "up")
            self.assertEqual(value["part"]["left"]["kind"], "Binary")
            self.assertEqual(value["part"]["left"]["left"]["kind"], "GenvarRef")
            self.assertEqual(value["part"]["right"], {"kind": "ParamRef", "name": "W"})

    def test_generated_static_window_after_fixed_unpacked_element_is_retained(self):
        module = self.extract(
            "module top #(parameter int W = 4)"
            " (output logic [W-1:0] y [0:1]);"
            " logic signed [15:0] mem [0:W-1];"
            " generate for (genvar r = 0; r < 2; r++) begin : g"
            " assign y[r] = mem[r][r*W +: W];"
            " end endgenerate endmodule")
        unsupported = sv_kinds(module)
        self.assertEqual(unsupported, [])
        value = strip(module["generates"][0]["body"][0]["value"])
        self.assertEqual(value["kind"], "ArraySel")
        self.assertEqual(value["name"], "mem")
        self.assertEqual(value["unpacked"], True)
        self.assertEqual(value["indices"][0]["kind"], "GenvarRef")
        self.assertEqual(value["part"]["mode"], "up")
        self.assertEqual(value["part"]["left"]["left"]["kind"], "GenvarRef")

    def test_runtime_unpacked_element_window_remains_refused(self):
        module = self.extract(
            "module top #(parameter int W = 4)"
            " (input logic [W-1:0] base, input logic [1:0] sel,"
            " output logic [W-1:0] y);"
            " logic signed [15:0] mem [0:1];"
            " assign y = mem[sel][base +: W]; endmodule")
        self.assertEqual(sv_kinds(module),
                         ["RangeSelectExpression:dynamic-indexed"])

    def test_static_unpacked_window_preserves_overridable_index(self):
        for selector, expected in (("P", {"kind": "ParamRef", "name": "P"}),
                                   ("1", {"kind": "Int", "value": 1})):
            with self.subTest(selector=selector):
                module = self.extract(
                    "module top #(parameter int P=1)(output wire [1:0] y);"
                    " logic [7:0] m [0:P+1];"
                    f" assign y=m[{selector}][P +: 2]; endmodule")
                self.assertEqual(sv_kinds(module), [])
                value = strip(module["processes"][0]["value"])
                self.assertEqual(value["kind"], "ArraySel")
                self.assertTrue(value["unpacked"])
                self.assertEqual(value["indices"], [expected])
                self.assertEqual(value["part"]["left"], {"kind": "ParamRef", "name": "P"})

    def test_flat_window_uses_declared_cell(self):
        for bounds, base, expected in (("7:0", "1", "PartSel"),
                                       ("0:7", "3", "ArraySel"),
                                       ("8:1", "3", "ArraySel"),
                                       ("7:0", "P", "ArraySel")):
            with self.subTest(bounds=bounds, base=base):
                module = self.extract(
                    "module top #(parameter int P=1)(input wire [7:0] a, output wire [1:0] y);"
                    f" wire [{bounds}] m [0:0]; assign m[0]=a;"
                    f" assign y=m[0][{base} +: 2]; endmodule")
                self.assertEqual(sv_kinds(module), [])
                self.assertIn("m[0]", [d["name"] for d in module["decls"]])
                value = strip(module["processes"][-1]["value"])
                self.assertEqual(value["kind"], expected)
                if expected == "PartSel":
                    self.assertEqual(value["value"], {"kind": "Ident", "name": "m[0]"})
                else:
                    self.assertEqual(value["name"], "m[0]")
                    self.assertEqual(value["indices"], [])
                    self.assertNotIn("unpacked", value)

    def test_flat_window_never_freezes_overridable_cell(self):
        module = self.extract(
            "module top #(parameter int P=1)(output wire [1:0] y);"
            " logic [7:0] m [0:2]; assign y=m[P][P +: 2]; endmodule")
        self.assertIn("RangeSelectExpression:dynamic-indexed", sv_kinds(module))

    def test_mixed_unpacked_window_is_dynamic(self):
        for selector, base in (("L+sel", "P"), ("i+sel", "P"), ("sel^i", "P"),
                               ("P+(sel ? 1 : 0)", "P"), ("i", "P+sel")):
            with self.subTest(selector=selector, base=base):
                module = self.extract(
                    "module top #(parameter int P=1)(input logic sel, output wire [3:0] y);"
                    " localparam int L=1; logic [7:0] m [0:P+1];"
                    " for (genvar i=0; i<2; ++i) begin:g"
                    f" assign y[2*i +: 2]=m[{selector}][{base} +: 2]; end endmodule")
                self.assertIn("RangeSelectExpression:dynamic-indexed", sv_kinds(module))

    def test_ordinary_function_window_requires_single_packed_dimension(self):
        for dims, width in (("[7:0]", 2), ("[3:0][1:0]", 4)):
            with self.subTest(dims=dims):
                module = self.extract(
                    f"module top #(parameter int P=1)(input logic {dims} a,"
                    f" output wire [{width-1}:0] y);"
                    f" function automatic logic [{width-1}:0] f(input logic signed {dims} v);"
                    " return v[P +: 2]; endfunction assign y=f(a); endmodule")
                function = module["functions"][0]
                if dims == "[7:0]":
                    value = strip(function["body"])
                    self.assertEqual(value["kind"], "ArraySel")
                    self.assertEqual(value["name"], "v")
                    self.assertEqual(value["part"]["left"], {"kind": "ParamRef", "name": "P"})
                else:
                    self.assertNotIn("body", function)

    def test_runtime_base_read_is_a_value_expression(self):
        module = self.extract(
            "module top #(parameter int W = 3) (input logic [7:0] v,"
            " input logic [2:0] sel, output logic [3:0] u, output logic [3:0] d,"
            " output logic [W-1:0] l); assign u = v[sel +: 4];"
            " assign d = v[sel -: 4]; assign l = v[sel*W +: W]; endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        up, down, lane = (strip(p["value"]) for p in module["processes"])
        self.assertEqual(up, {
            "kind": "ArraySel", "name": "v", "indices": [],
            "part": {"mode": "up", "left": {"kind": "Ident", "name": "sel"},
                     "right": {"kind": "Int", "value": 4}}})
        self.assertEqual(down["part"]["mode"], "down")
        # `sel*W` keeps its value-tier meaning: a 32-bit product.
        self.assertEqual(lane["part"]["left"]["kind"], "Binary")
        self.assertEqual(lane["part"]["left"]["op"], "*")
        self.assertEqual(lane["part"]["right"], {"kind": "ParamRef", "name": "W"})

    def test_runtime_base_on_descending_nonzero_range(self):
        module = self.extract(
            "module top (input logic [7:4] q, input logic [2:0] sel,"
            " output logic [1:0] y); assign y = q[sel +: 2]; endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        self.assertEqual(module["processes"][0]["value"]["kind"], "ArraySel")

    def test_runtime_base_on_canonical_ascending_range(self):
        module = self.extract(
            "module top (input logic [0:7] q, input logic [2:0] sel,"
            " output logic [1:0] up, output logic [1:0] down);"
            " assign up = q[sel +: 2]; assign down = q[sel -: 2]; endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        up, down = (strip(p["value"]) for p in module["processes"])
        self.assertEqual(up["kind"], "ArraySel")
        self.assertEqual(up["part"]["mode"], "up")
        self.assertEqual(down["kind"], "ArraySel")
        self.assertEqual(down["part"]["mode"], "down")

    def test_package_qualified_constant_base_stays_source_shaped(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "range_pkg.sv": (
                    "package range_const_pkg; localparam int BASE = 2; "
                    "localparam int WIDTH = 4; endpackage\n"),
                "data_pkg.sv": (
                    "package range_data_pkg; typedef logic [7:0] data_t; "
                    "endpackage\n"),
                "top.sv": (
                    "module top (input range_data_pkg::data_t a, "
                    "output logic [range_const_pkg::WIDTH-1:0] y); "
                    "assign y = a[range_const_pkg::BASE +: "
                    "range_const_pkg::WIDTH]; endmodule\n"),
            }
            paths = []
            for name, text in sources.items():
                path = root / name
                path.write_text(text)
                paths.append(str(path))
            out = root / "top.json"
            extract.process_symbolic("top", paths, [], str(out))
            module = json.loads(out.read_text())["design"]["modules"][0]
        value = module["processes"][0]["value"]
        self.assertNotIn("Unsupported", kinds(module))
        self.assertEqual(value["kind"], "ArraySel")
        self.assertEqual(value["part"]["mode"], "up")
        self.assertEqual(value["part"]["left"]["kind"], "ParamRef")
        self.assertEqual(value["part"]["left"]["from_package"],
                         "range_const_pkg")
        self.assertEqual(value["part"]["right"]["kind"], "ParamRef")
        self.assertEqual(value["part"]["right"]["from_package"],
                         "range_const_pkg")

    def test_runtime_base_on_nonzero_ascending_range_stays_source_shaped(self):
        module = self.extract(
            "module top (input logic [2:9] q, input logic [3:0] sel,"
            " output logic [1:0] y); assign y = q[sel +: 2]; endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        self.assertEqual(module["processes"][0]["value"]["kind"], "ArraySel")
        self.assertEqual(module["processes"][0]["value"]["part"]["mode"], "up")

    def test_generate_indexed_select_from_signed_source_is_source_shaped(self):
        # A part-select is unsigned by rule even when its packed source is
        # signed.  The generate label is an instance-local constant, so the
        # symbolic envelope must retain the window for per-point lowering.
        module = self.extract(
            "module top #(parameter int N = 2, parameter int W = 4)"
            " (input logic signed [N*W-1:0] v,"
            " output logic [W-1:0] y);"
            " for (genvar i = 0; i < N; i++) begin : g"
            " assign y = v[i*W +: W]; end endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        value = strip(module["generates"][0]["body"][0]["value"])
        self.assertEqual(value["kind"], "ArraySel")
        self.assertEqual(value["part"]["mode"], "up")

    def test_signed_runtime_base_is_loud(self):
        module = self.extract(
            "module top (input logic [7:0] v, input logic [2:0] sel,"
            " output logic [1:0] y); assign y = v[$signed(sel) +: 2]; endmodule")
        self.assertEqual(sv_kinds(module),
                         ["RangeSelectExpression:dynamic-signed-base"])

    def test_runtime_base_wider_than_32_bits_is_refused(self):
        # A 32-bit base is admitted (both oracles read it as an int); a wider
        # one is refused with its own kind (Icarus truncates, Yosys does not).
        module = self.extract(
            "module top (input logic [7:0] v, input logic [31:0] b32,"
            " input logic [39:0] b40, output logic [3:0] y0, output logic [3:0] y1);"
            " assign y0 = v[b32 +: 4]; assign y1 = v[b40 +: 4]; endmodule")
        self.assertEqual(sv_kinds(module), ["RangeSelectExpression:dynamic-wide-base"])
        self.assertEqual(module["processes"][0]["value"]["kind"], "ArraySel")

    def test_runtime_base_outside_the_tier_keeps_multidimensional_refusal(self):
        module = self.extract(
            "module top (input logic [0:7] u, input logic [1:0][3:0] m,"
            " input logic [2:0] sel, output logic [1:0] y0, output logic [1:0] y1);"
            " assign y0 = u[sel +: 2]; assign y1 = m[1][sel +: 2]; endmodule")
        self.assertEqual(sv_kinds(module),
                         ["RangeSelectExpression:dynamic-indexed"])

    def test_runtime_base_target_is_refused(self):
        module = self.extract(
            "module top (input logic [2:0] sel, output logic [7:0] t);"
            " always_comb begin t = 8'h00; t[sel +: 2] = 2'b11; end endmodule")
        self.assertEqual(sv_kinds(module),
                         ["AssignmentExpression:packed-vector-part-select"])

    def test_overhanging_procedural_targets_stay_symbolic(self):
        module = self.extract(
            "module top #(parameter int N = 4) (input logic [3:0] b,"
            " output logic [7:0] w); always_comb begin w = '0;"
            " w[N-6 +: 4] = b; end endmodule")
        self.assertNotIn("Unsupported", kinds(module))
        target = strip(module["processes"][0]["body"]["stmts"][1]["target"])
        self.assertEqual(target["kind"], "ArraySel")
        self.assertEqual(target["part"]["left"]["kind"], "Binary")

    def test_package_constant_indexed_select_is_refused(self):
        module = self.extract(
            "package cast_pkg; localparam logic [15:0] WORDS = {8'd8, 8'd4};"
            " endpackage"
            " module top (input logic [7:0] i, output logic [7:0] o);"
            " function automatic bit aligned(); bit ok; ok = 1'b1;"
            " for (int unsigned k = 0; k < 2; k++) begin"
            " if ((32'(cast_pkg::WORDS[k*8 +: 8]) % 4) != 0) ok = 1'b0;"
            " end return ok; endfunction"
            " localparam int unsigned OFFSET = aligned() ? 8 : 3;"
            " assign o = i + OFFSET[7:0]; endmodule")
        self.assertEqual(kinds(module).count("PartSel"), 1)
        self.assertEqual(module["processes"][0]["value"]["right"]["value"].get("name"),
                         "OFFSET")
        self.assertIn("ConversionExpression:Explicit", sv_kinds(module))

    def test_constant_function_indexed_selects_and_result_target_are_retained(self):
        module = self.extract(
            "module top (output logic [1:0] up, output logic [1:0] down,"
            " output logic [1:0] plain, output logic [7:0] changed);"
            " function automatic logic [1:0] pick_up(input logic [7:0] value,"
            " input int unsigned base); pick_up = value[base +: 2]; endfunction"
            " function automatic logic [1:0] pick_down(input logic [7:0] value,"
            " input int unsigned base); pick_down = value[base -: 2]; endfunction"
            " function automatic logic [1:0] pick_plain(input logic [7:0] value);"
            " pick_plain = value[3:2]; endfunction"
            " function automatic logic [7:0] set_bits(input logic [7:0] value,"
            " input int unsigned base); set_bits = value;"
            " set_bits[base +: 2] = 2'b11; endfunction"
            " localparam logic [1:0] a = pick_up(8'b10110100, 2);"
            " localparam logic [1:0] b = pick_down(8'b10110100, 3);"
            " localparam logic [1:0] c = pick_plain(8'b10110100);"
            " localparam logic [7:0] d = set_bits(8'b10110100, 2);"
            " assign up = a; assign down = b; assign plain = c;"
            " assign changed = d; endmodule")
        functions = {item["name"]: item for item in module["functions"]}
        self.assertEqual(functions["pick_up"]["stmts"][0]["value"]["kind"],
                         "ArraySel")
        self.assertEqual(functions["pick_up"]["stmts"][0]["value"]["part"]["mode"],
                         "up")
        self.assertEqual(functions["pick_down"]["stmts"][0]["value"]["kind"],
                         "ArraySel")
        self.assertEqual(functions["pick_down"]["stmts"][0]["value"]["part"]["mode"],
                         "down")
        self.assertEqual(functions["pick_plain"]["stmts"][0]["value"]["kind"],
                         "PartSel")
        target = functions["set_bits"]["stmts"][1]["target"]
        self.assertEqual(target["kind"], "ArraySel")
        self.assertEqual(target["name"], "set_bits")
        self.assertEqual(target["part"]["mode"], "up")
        self.assertNotIn("AssignmentExpression:function-body", sv_kinds(module))


if __name__ == "__main__":
    unittest.main()
