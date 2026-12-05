import unittest
import json
import tempfile

import gen_tb2


class NestedPortTestbench(unittest.TestCase):
    def test_reconstructs_multidimensional_flattened_ports(self):
        ports = [
            ("a[1][2]", "in", 4, True),
            ("a[1][1]", "in", 4, True),
            ("a[0][2]", "in", 4, True),
            ("a[0][1]", "in", 4, True),
            ("y[1][2]", "out", 4, True),
            ("y[1][1]", "out", 4, True),
            ("y[0][2]", "out", 4, True),
            ("y[0][1]", "out", 4, True),
        ]
        case = {
            "name": "nested",
            "signals": ["a[1][2]", "y[0][1]"],
            "stimulus": [{"a[1][2]": "1010"}],
        }
        text = gen_tb2.generate_tb2("top", ports, case)
        self.assertIn("logic signed [3:0] a [1:0] [2:1];", text)
        self.assertIn("logic signed [3:0] y [1:0] [2:1];", text)
        self.assertIn("top dut (.a(a), .y(y));", text)
        self.assertIn("a[1][2] = 4'b1010;", text)
        self.assertIn("dut.y[0][1]", text)

    def test_edge_protocol_has_x_start_preamble_and_return_slot(self):
        ports = [("clk", "in", 1, False), ("rst_n", "in", 1, False),
                 ("d", "in", 1, False), ("q", "out", 1, False)]
        case = {
            "name": "edge-protocol",
            "signals": ["q"],
            "stimulus": [{"rst_n": "0", "d": "1"}],
            "clock_edge": "posedge",
            "_edge_inputs": [("clk", "posedge"), ("rst_n", "negedge")],
        }
        text = gen_tb2.generate_tb2("top", ports, case)
        self.assertIn("logic clk;  // edge-controlled input starts at x", text)
        self.assertIn("logic rst_n;", text)
        self.assertLess(text.index("rst_n = 1'b1;"), text.index("d = 1'b1;"))
        self.assertLess(text.index("rst_n = 1'b0;"), text.index("clk = 1'b1;"))
        self.assertLess(text.index('$display("CYCLE'), text.rindex("clk = 1'b0;"))

    def test_edge_inputs_come_from_retained_envelope_nodes(self):
        # n1m_neg_pmix waits on both edges of clk: no inactive level, so the
        # row must declare the start level (decision 2026-12-01).
        path = "Examples/system-verilog/sem2/n1m_neg_pmix/n1m_neg_pmix.sv.json"
        with self.assertRaises(gen_tb2.TbError):
            gen_tb2.edge_inputs_from_envelope(path)
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path, {"clk": "1"}),
                         [("clk", "level:1")])

    def test_edge_qualifier_names_both_polarities(self):
        # `@(edge t)` is a posedge or a negedge (IEEE 1800-2023 §9.4.2): no
        # inactive level, so the row must declare one (issue 13 round 3).
        envelope = {
            "design": {"kind": "Module", "ports": [{"name": "t"}, {"name": "d"}],
                       "items": [{"kind": "AlwaysEvent",
                                  "events": [{"signal": "t", "edge": "edge"}]}]}
        }
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as handle:
            json.dump(envelope, handle)
            handle.flush()
            with self.assertRaises(gen_tb2.TbError):
                gen_tb2.edge_inputs_from_envelope(handle.name)
            self.assertEqual(gen_tb2.edge_inputs_from_envelope(handle.name, {"t": "0"}),
                             [("t", "level:0")])

    def test_internal_signal_under_edge_is_not_an_edge_input(self):
        # Only the top module's input ports are edge inputs (the kernel's
        # edgeInputLevels filters the same way, before the polarity check):
        # an output or internal signal under `edge` is driven inside the
        # design and has no preamble (issue 13 round 4; the r3 audit's a09,
        # a44, a46).  An input under `edge` still needs a declared level.
        def envelope(edge_signal):
            return {"top": "m", "design": {"modules": [{
                "kind": "Module", "name": "m",
                "ports": [{"name": "d", "dir": "in"}, {"name": "g", "dir": "out"}],
                "items": [{"kind": "AlwaysEvent",
                           "events": [{"signal": edge_signal, "edge": "edge"}]}]}]}}
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as handle:
            json.dump(envelope("g"), handle)
            handle.flush()
            self.assertEqual(gen_tb2.edge_inputs_from_envelope(handle.name), [])
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as handle:
            json.dump(envelope("d"), handle)
            handle.flush()
            with self.assertRaises(gen_tb2.TbError):
                gen_tb2.edge_inputs_from_envelope(handle.name)
            self.assertEqual(gen_tb2.edge_inputs_from_envelope(handle.name, {"d": "1"}),
                             [("d", "level:1")])

    def test_inactive_level_is_taken_over_every_event_control(self):
        # posedge in one process and negedge in another: both polarities.
        envelope = {
            "design": {"kind": "Module", "ports": [{"name": "r"}, {"name": "clk"}],
                       "items": [
                           {"kind": "AlwaysEvent", "events": [{"signal": "r", "edge": "posedge"}]},
                           {"kind": "AlwaysPosedge", "clock": "clk", "areset_n": "r"}]}
        }
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as handle:
            json.dump(envelope, handle)
            handle.flush()
            with self.assertRaises(gen_tb2.TbError):
                gen_tb2.edge_inputs_from_envelope(handle.name)
            self.assertEqual(gen_tb2.edge_inputs_from_envelope(handle.name, {"r": "1"}),
                             [("r", "level:1"), ("clk", "posedge")])

    def test_async_reset_is_an_edge_input_from_the_envelope(self):
        path = "Examples/system-verilog/seq_async_reset/async_reset_ff_profile.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path),
                         [("clk", "posedge"), ("rstn", "negedge")])

    def test_expression_shaped_always_ff_controls_are_edge_inputs(self):
        path = "Examples/system-verilog/always_ff_expression_clock/always_ff_expression_clock.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path),
                         [("bus", "posedge")])

    def test_expression_shaped_clock_and_reset_controls_are_edge_inputs(self):
        path = "Examples/system-verilog/always_ff_vector_reset_accept/always_ff_vector_reset_accept.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path),
                         [("clk", "posedge"), ("rst", "posedge")])

    def test_compound_event_expression_keeps_all_signal_inputs(self):
        envelope = {
            "design": {"kind": "Module", "ports": [
                {"name": "a"}, {"name": "b"}], "items": [{
                    "kind": "AlwaysFFExpr", "edge": "pos",
                    "expression": {"kind": "Binary", "op": "and",
                                    "left": {"kind": "Ident", "name": "a"},
                                    "right": {"kind": "Ident", "name": "b"}}
                }]}
        }
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as handle:
            json.dump(envelope, handle)
            handle.flush()
            self.assertEqual(gen_tb2.edge_inputs_from_envelope(handle.name),
                             [("a", "posedge"), ("b", "posedge")])

    def test_level_event_expression_and_iff_are_data(self):
        expression_path = "Examples/system-verilog/always_event_binary/always_event_binary.sv.json"
        # Level events and iff guards name data inputs, not edge inputs.
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(expression_path), [])
        # This fixture waits on `edge` (both polarities, §9.4.2): no inactive
        # level, so a row must declare its start levels.
        iff_path = "Examples/system-verilog/always_event_binary_explicit_edge_iff/always_event_binary_explicit_edge_iff.sv.json"
        with self.assertRaises(gen_tb2.TbError):
            gen_tb2.edge_inputs_from_envelope(iff_path)

    def test_always_ff_iff_guard_is_data(self):
        path = "Examples/system-verilog/always_ff_event_iff/always_ff_event_iff.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path),
                         [("clk", "posedge")])

    def test_level_wait_event_controls_are_data(self):
        path = "Examples/system-verilog/event_wait_expression_accept/event_wait_expression_accept.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path), [])

    def test_named_events_are_not_mistaken_for_input_edges(self):
        path = "Examples/system-verilog/event_named_accept/event_named_accept.sv.json"
        self.assertEqual(gen_tb2.edge_inputs_from_envelope(path), [])


if __name__ == "__main__":
    unittest.main()
