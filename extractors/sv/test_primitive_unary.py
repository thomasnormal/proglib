"""Clause 28 admission boundary for scalar built-in unary gates."""

import json
import tempfile
import unittest
from pathlib import Path

import extract


def symbolic_module(source):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "primitive.sv"
        output = Path(directory) / "primitive.sv.json"
        path.write_text(source)
        extract.process_symbolic("top", [str(path)], [], str(output))
        return json.loads(output.read_text())["design"]["modules"][0]


def unsupported_kinds(value):
    found = []
    if isinstance(value, dict):
        if value.get("kind") == "Unsupported":
            found.append(value.get("sv_kind"))
        for child in value.values():
            found.extend(unsupported_kinds(child))
    elif isinstance(value, list):
        for child in value:
            found.extend(unsupported_kinds(child))
    return found


def primitive_unsupported_kinds(value):
    return [kind for kind in unsupported_kinds(value)
            if kind.startswith("PrimitiveInstanceSymbol:")]


class PrimitiveUnaryAdmission(unittest.TestCase):
    def test_all_truth_table_gates_share_the_admitted_set(self):
        for op in ("and", "or", "xor", "xnor", "nand", "nor", "buf", "not"):
            arities = (1,) if op in ("buf", "not") else (1, 2, 3, 4)
            for arity in arities:
                inputs = ",".join(("a", "b", "c", "d")[:arity])
                module = symbolic_module(
                    f"module top(input logic a,b,c,d, output wire y); "
                    f"{op} g(y, {inputs}); endmodule"
                )
                self.assertEqual(primitive_unsupported_kinds(module), [],
                                 (op, arity))
                self.assertEqual(module["primitives"][0]["op"], op)

    def test_conditional_gate_stays_a_named_refusal(self):
        module = symbolic_module(
            "module top(input logic a,en, output wire y); "
            "bufif1 g(y, a, en); endmodule"
        )
        self.assertEqual(module.get("primitives", []), [])
        refusals = []

        def collect(value):
            if isinstance(value, dict):
                if value.get("kind") == "Unsupported":
                    refusals.append(value)
                for child in value.values():
                    collect(child)
            elif isinstance(value, list):
                for child in value:
                    collect(child)

        collect(module)
        self.assertTrue(any(
            item.get("sv_kind") == "PrimitiveInstanceSymbol:PrimitiveInstance"
            and "bufif1" in item.get("text", "")
            for item in refusals), refusals)

    def test_scalar_no_delay_unary_gate_is_retained(self):
        module = symbolic_module(
            "module top(input logic a, output wire y); buf g(y, a); endmodule"
        )
        # A net port with a primitive driver is still reported by the
        # declaration-level net-z census.  This test is about the primitive
        # admission itself, so inspect only primitive refusals here.
        self.assertEqual(primitive_unsupported_kinds(module), [])
        self.assertEqual(module["primitives"][0]["op"], "buf")

    def test_variable_output_target_is_refused_as_non_net(self):
        for source in (
            "module top(input logic a, output logic y); buf g(y, a); endmodule",
            "module top(input logic a); logic y; buf g(y, a); endmodule",
        ):
            module = symbolic_module(
                source
            )
            self.assertEqual(
                primitive_unsupported_kinds(module),
                ["PrimitiveInstanceSymbol:non-net-output"],
                source,
            )

    def test_delay_and_strength_remain_named_refusals(self):
        for source, reason in (
            ("buf #(1) g(y, a);", "PrimitiveInstanceSymbol:delay"),
            ("buf (strong1, pull0) g(y, a);", "PrimitiveInstanceSymbol:strength"),
        ):
            module = symbolic_module(
                "module top(input logic a, output logic y); %s endmodule" % source
            )
            self.assertEqual(unsupported_kinds(module), [reason], source)

    def test_multiple_unary_outputs_remain_named_refusal(self):
        module = symbolic_module(
            "module top(input logic a, output logic y1, y2); "
            "buf g(y1, y2, a); endmodule"
        )
        self.assertEqual(unsupported_kinds(module),
                         ["PrimitiveInstanceSymbol:unary-output-arity:g"],
                         module)

    def test_wide_source_terminal_is_refused_before_resize(self):
        for op in ("buf", "not"):
            module = symbolic_module(
                "module top(input logic [1:0] a, output wire y); "
                f"{op} g(y, a); endmodule"
            )
            self.assertEqual(
                primitive_unsupported_kinds(module),
                ["PrimitiveInstanceSymbol:non-scalar-terminal"],
                (op, module),
            )

    def test_wide_wire_port_is_refused_before_context_resize(self):
        module = symbolic_module(
            "module top(input wire [1:0] a); wire y; "
            "buf g(y, a); endmodule"
        )
        self.assertEqual(
            primitive_unsupported_kinds(module),
            ["PrimitiveInstanceSymbol:non-scalar-terminal"],
            module,
        )


if __name__ == "__main__":
    unittest.main()
