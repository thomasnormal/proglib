"""IEEE 1800-2023 §§27.4 and 26.3. Bind the symbol of each loop iteration."""

import json
from pathlib import Path
import tempfile
import unittest

import extract


class GenvarBinding(unittest.TestCase):
    def loops(self, source):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work) / "top.sv"
            out = Path(work) / "top.json"
            src.write_text(source)
            for proc in (False, True):
                extract.process_symbolic("top", [str(src)], [], str(out),
                                         retain_proc_rewrites=proc, allow_errors=False)
                loop, = json.loads(out.read_text())["design"]["modules"][0]["generates"]
                self.assertEqual(loop["kind"], "GenerateFor")
                self.assertEqual(loop["bound"]["left"]["kind"], "GenvarRef")
                yield loop

    def test_packed_register(self):
        for loop in self.loops("""
            module top(input logic clk, input logic [1:0] x, output logic [1:0] y);
              for (genvar i=0; i<2; ++i) begin : stage
                logic [i:0] r;
                always_ff @(posedge clk) r <= x;
                assign y[i] = r[i];
              end
            endmodule
        """):
            self.assertEqual(loop["resolved_count"], 2)
            reg, process, assign = loop["body"]
            msb = reg["width"]["packed"][0]["msb"]
            self.assertEqual((msb["kind"], msb["name"]), ("GenvarRef", "i"))
            self.assertEqual(process["kind"], "AlwaysPosedge")
            self.assertEqual(assign["value"]["index"]["kind"], "GenvarRef")

    def test_outer_and_inner_ranges(self):
        for loop in self.loops("""
            module top;
              genvar i;
              for (i=0; i<2; ++i) begin : stage
                for (genvar j=1; j<=2; ++j) begin : bank
                  logic [i+j:j] r;
                end
                logic [i:0] s;
              end
            endmodule
        """):
            inner, after = loop["body"]
            reg, = inner["body"]
            dim, = reg["width"]["packed"]
            refs = [dim["msb"]["left"], dim["msb"]["right"], dim["lsb"],
                    after["width"]["packed"][0]["msb"]]
            self.assertEqual([(n["kind"], n["name"]) for n in refs],
                             [("GenvarRef", name) for name in ("i", "j", "j", "i")])

    def test_package_member(self):
        for loop in self.loops("""
            package limits;
              parameter int i = 3;
            endpackage
            module top(input logic [3:0] x, output logic [1:0] y);
              genvar i;
              for (i=0; i<2; ++i) begin : stage
                logic [limits::i:0] r;
                assign r = x;
                assign y[i] = r[limits::i-i];
              end
            endmodule
        """):
            reg, _, assign = loop["body"]
            index = assign["value"]["index"]
            for ref in (reg["width"]["packed"][0]["msb"], index["left"]):
                self.assertEqual((ref["kind"], ref.get("from_package")), ("ParamRef", "limits"))
            self.assertEqual(index["right"]["kind"], "GenvarRef")

    def test_nested_localparam(self):
        for loop in self.loops("""
            module top(input logic [2:0] x, output logic [1:0] y);
              for (genvar i=1; i<2; ++i) begin : stage
                if (i==1) begin : inner
                  localparam int i = 2;
                  logic [i:0] r;
                  assign r = x;
                  assign y = r[i:1];
                end
              end
            endmodule
        """):
            branch, = loop["body"]
            self.assertEqual(branch["cond"]["left"]["kind"], "GenvarRef")
            self.assertEqual(len(branch["then"]), 4)
            param, reg, _, assign = branch["then"]
            self.assertEqual(param["kind"], "Unsupported")
            self.assertEqual(param["sv_kind"], "GenerateDecl:LocalParam")
            self.assertIn("shadows a genvar", param["text"])
            for ref in (reg["width"]["packed"][0]["msb"], assign["value"]["msb"]):
                self.assertEqual((ref["kind"], ref["name"]), ("ParamRef", "i"))
