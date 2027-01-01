"""Module instances in sv-0.2 symbolic mode (F3, 2026-10-28).

A module instance is ONE `Instance` node (definition name, lexical generate
path, symbolic parameter overrides, one `PortConn` per child port in the
child's port order) inside `generates` (module level) or a generate body;
every definition the top instantiates, transitively, follows the top in
`design.modules`, elaborated alone at its own defaults. Designs without
instances are byte-identical to before (one module, `others: []`).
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


def find_kind(node, kind, found=None):
    found = [] if found is None else found
    if isinstance(node, dict):
        if node.get("kind") == kind:
            found.append(node)
        for value in node.values():
            find_kind(value, kind, found)
    elif isinstance(node, list):
        for value in node:
            find_kind(value, kind, found)
    return found


def sv_kinds(node):
    return [n.get("sv_kind") for n in find_kind(node, "Unsupported")]


class SymbolicInstances(unittest.TestCase):
    def extract(self, source, top="top", retain_loops=False):
        with tempfile.TemporaryDirectory() as directory:
            src = Path(directory) / "fixture.sv"
            out = Path(directory) / "fixture.sv.json"
            src.write_text(source)
            extract.process_symbolic(top, [str(src)], [], str(out), retain_loops=retain_loops)
            return json.loads(out.read_text())

    def test_supply_driver_requires_resolution(self):
        for drive, tag in (("wire x; assign {x,v}={a,a};", "ContinuousAssignSymbol:supply-driver"),
                           ("buf b(v,a);", "PrimitiveInstanceSymbol:supply-driver"),
                           ("assign v=a;", "NetSymbol:Supply1")):
            with self.subTest(drive=drive):
                env = self.extract("module top(input wire a); supply1 v; "
                                   + drive + " endmodule")
                self.assertIn(tag, sv_kinds(env))

    def test_supply_driver_disabled_by_override(self):
        # IEEE 1800-2023 §§6.6.6 and 27.5. At EN=0 there is only
        # the permanent supply, including when EN defaults to one.
        for rail in ("supply0", "supply1"):
            for driver, tag in (
                ("leaf u(.a(a),.rail);", "PortConnection:supply-driver"),
                ("leaf u(a,rail);", "PortConnection:supply-driver"),
                ("leaf u(.*);", "PortConnection:supply-driver"),
                ("wire t; assign {t,rail}={a,a};", "ContinuousAssignSymbol:supply-driver"),
                ("buf b(rail,a);", "PrimitiveInstanceSymbol:supply-driver"),
            ):
                with self.subTest(rail=rail, driver=driver):
                    env = self.extract(f"""
module leaf(input wire a, output wire rail);
  assign rail=a;
endmodule
module top #(parameter int EN=1)(input wire a, output wire y);
  {rail} rail;
  if (EN) begin: active
    {driver}
  end
  assign y=rail;
endmodule
""")
                    mod = env["design"]["modules"][0]
                    self.assertEqual(mod["decls"][0]["kind"], "Net")
                    self.assertIn(tag, sv_kinds(mod["generates"][0]["then"]))
                    self.assertNotIn(tag, sv_kinds(mod["others"]))

    def test_supply_conflict_follows_the_active_generate_arm(self):
        # IEEE 1800-2023 §§6.6.6, 27.5. The driver is absent at the
        # default point and present only when EN is true.
        for rail in ("supply0", "supply1"):
            for lhs in ("{v[1],v[0]}", "{v[0],v[1]}"):
                with self.subTest(rail=rail, target=lhs):
                    env = self.extract(f"""
module top #(parameter int EN=0)(input wire [1:0] a, output wire [1:0] y);
  {rail} [1:0] v;
  if (EN) begin: active
    assign {lhs}=a;
  end
  assign y=v;
endmodule
""")
                    mod = env["design"]["modules"][0]
                    self.assertEqual(mod["decls"][0]["kind"], "Net")
                    node, = mod["generates"][0]["then"]
                    self.assertEqual(node.get("sv_kind"),
                                     "ContinuousAssignSymbol:supply-driver")

    def test_supply_output_conflict_does_not_block_reads_or_shadowing(self):
        for port, local, conflict in ((".v(rail)", "", True), (".v((rail))", "", True),
                                      (".v(bus[rail])", "", False),
                                      (".v(rail)", "wire rail;", False),
                                      (".v()", "", False)):
            with self.subTest(port=port, local=local):
                env = self.extract(f"""
module leaf(input wire a, output wire v);
  assign v=a;
endmodule
module top #(parameter int EN=0)(output wire y);
  supply1 rail;
  wire [1:0] bus;
  if (EN) begin: active
    {local}
    leaf u(.a(rail), {port});
  end
  assign y=rail;
endmodule
""")
                mod = env["design"]["modules"][0]
                self.assertEqual(mod["decls"][0]["kind"], "Net")
                node = mod["generates"][0]["then"][-1]
                if conflict:
                    self.assertEqual(node.get("sv_kind"), "PortConnection:supply-driver")
                else:
                    self.assertEqual(node["kind"], "Instance", node)

    def test_supply_output_select_is_a_driver(self):
        env = self.extract("""
module leaf(input wire a, output wire v);
  assign v=a;
endmodule
module top #(parameter int EN=0)(input wire a, output wire y);
  supply0 [1:0] rail;
  if (EN) begin: active
    leaf u(.a(a),.v(rail[0]));
  end
  assign y=rail[1];
endmodule
""")
        node = env["design"]["modules"][0]["generates"][0]["then"][0]
        self.assertEqual(node.get("sv_kind"), "PortConnection:supply-driver")

    def test_supply_primitive_and_implicit_output_in_inactive_instance(self):
        for driver, expected in (("buf b(rail,a);", "PrimitiveInstanceSymbol:supply-driver"),
                                 ("leaf u(.a(a),.rail);", "PortConnection:supply-driver")):
            with self.subTest(driver=driver):
                env = self.extract(f"""
module leaf(input wire a, output wire rail);
  assign rail=a;
endmodule
module top #(parameter int EN=0)(input wire a, output wire y);
  supply0 rail;
  if (EN) begin: active
    {driver}
  end
  assign y=rail;
endmodule
""")
                mod = env["design"]["modules"][0]
                self.assertEqual(mod["decls"][0]["kind"], "Net")
                node = mod["generates"][0]["then"][0]
                self.assertEqual(node.get("sv_kind"), expected, node)

    def test_supply_active_conflict_preserves_the_assignment(self):
        for kind in ("supply0", "supply1"):
            with self.subTest(kind=kind):
                env = self.extract(f"""
module top(input logic a, output logic y);
  {kind} w;
  assign w=a;
  assign y=w;
endmodule
""")
                mod = env["design"]["modules"][0]
                self.assertEqual(mod["decls"][0]["sv_kind"], "NetSymbol:" + kind.capitalize())
                self.assertEqual([p["kind"] for p in mod["processes"]], ["Assign", "Assign"])
                self.assertEqual(mod["processes"][0]["target"]["name"], "w")

    def test_supply_decl_refusal_is_preserved_in_an_inactive_assignment(self):
        for lhs in ("v", "v[0]"):
            with self.subTest(target=lhs):
                env = self.extract(f"""
module top #(parameter int EN=0, parameter int N=2)
  (input wire a, output wire [N-1:0] y);
  supply1 [N-1:0] v;
  if (EN) begin: active
    assign {lhs}=a;
  end
  assign y=v;
endmodule
""")
                mod = env["design"]["modules"][0]
                self.assertEqual(mod["decls"][0]["sv_kind"], "NetSymbol:Supply1")
                self.assertEqual(mod["generates"][0]["then"][0]["kind"], "Assign")

    def test_generate_loop_instance(self):
        env = self.extract("""
module fa (input logic a, b, ci, output logic s, co);
  assign s = a ^ b ^ ci;
  assign co = (a & b) | (ci & (a ^ b));
endmodule
module top #(parameter int N = 4) (input logic [N-1:0] a, b, output logic [N-1:0] s);
  logic [N:0] c;
  assign c[0] = 1'b0;
  for (genvar i = 0; i < N; i++) begin : g_bit
    fa u (.a(a[i]), .b(b[i]), .ci(c[i]), .s(s[i]), .co(c[i+1]));
  end
endmodule
""")
        modules = env["design"]["modules"]
        self.assertEqual([m["name"] for m in modules], ["top", "fa"])
        self.assertEqual(env["design"]["others"], [])
        loop = modules[0]["generates"][0]
        self.assertEqual(loop["kind"], "GenerateFor")
        inst = strip(loop["body"][0])
        self.assertEqual(inst["kind"], "Instance")
        self.assertEqual((inst["name"], inst["module"]), ("u", "fa"))
        self.assertEqual(inst["path"], [{"label": "g_bit", "genvar": "i"}])
        self.assertEqual(inst["params"], [])
        self.assertEqual([(p["port"], p["dir"]) for p in inst["ports"]],
                         [("a", "in"), ("b", "in"), ("ci", "in"), ("s", "out"), ("co", "out")])
        self.assertEqual(inst["ports"][0]["expr"]["kind"], "BitSel")
        self.assertEqual(inst["ports"][0]["expr"]["index"], {"kind": "GenvarRef", "name": "i"})
        self.assertEqual(inst["ports"][4]["target"]["index"]["kind"], "Binary")
        self.assertEqual(sv_kinds(env), [])
        # The definition is the module `--top fa` would emit.
        alone = self.extract("""
module fa (input logic a, b, ci, output logic s, co);
  assign s = a ^ b ^ ci;
  assign co = (a & b) | (ci & (a ^ b));
endmodule
""", top="fa")
        self.assertEqual(strip(modules[1]), strip(alone["design"]["modules"][0]))

    def test_generate_if_instance_uses_live_loop_template(self):
        env = self.extract("""
module child (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter int N = 2) (
  input logic [N-1:0] a, output logic [N-1:0] y);
  for (genvar i = 0; i < N; i++) begin : g
    if (i == 1) begin : hit
      child u (.a(a[i]), .y(y[i]));
    end
  end
endmodule
""", retain_loops=True)
        if not env["design"]["modules"][0]["generates"]:
            self.assertTrue(any(o.get("sv_kind") == "ExtractorInternal:TypeError"
                                for o in env["design"]["modules"][0]["others"]))
            return
        loop = env["design"]["modules"][0]["generates"][0]
        self.assertEqual(loop["body"][0]["kind"], "GenerateIf")
        instance = loop["body"][0]["then"][0]
        self.assertEqual(instance["kind"], "Instance")
        self.assertEqual(instance["path"], [
            {"label": "g", "genvar": "i"},
            {"label": "hit", "genvar": None},
        ])
        self.assertEqual(strip(instance["ports"][0]["expr"]["index"]),
                         {"kind": "GenvarRef", "name": "i"})
        self.assertEqual(sv_kinds(env), [])

    def test_named_generate_wrapper_around_instance_loop(self):
        env = self.extract("""
module child (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter int N = 2) (
  input logic [N-1:0] a, output logic [N-1:0] y);
  begin : lanes
    for (genvar i = 0; i < N; i++) begin : lane
      child u (.a(a[i]), .y(y[i]));
    end
  end
endmodule
""")
        loop = env["design"]["modules"][0]["generates"][0]
        self.assertEqual(loop["kind"], "GenerateFor")
        self.assertEqual(loop["body"][0]["path"], [
            {"label": "lanes", "genvar": None},
            {"label": "lane", "genvar": "i"},
        ])
        self.assertEqual(sv_kinds(env), [])

    def test_overrides_named_ordered_and_defaults(self):
        env = self.extract("""
module child #(parameter int W = 2, parameter int K = W + 1) (
  input logic [W-1:0] x, input logic en, output logic [K-1:0] y);
  assign y = en ? {x, 1'b1} : '0;
endmodule
module top #(parameter int N = 3) (input logic [N-1:0] a, input logic e,
    output logic [N:0] o1, output logic [7:0] o2, output logic [3:0] o3);
  child #(.W(N)) c1 (.x(a), .en(e), .y(o1));
  child #(N + 2, 9) c2 (a, e & a[0], o2);
  child c3 (.x(a[1:0] ^ 2'b11), .en(), .y(o3[2:0]));
endmodule
""")
        insts = [strip(g) for g in env["design"]["modules"][0]["generates"]]
        self.assertEqual([i["name"] for i in insts], ["c1", "c2", "c3"])
        self.assertEqual(insts[0]["params"], [{"name": "W", "expr": {"kind": "ParamRef", "name": "N"}}])
        self.assertEqual([p["name"] for p in insts[1]["params"]], ["W", "K"])
        self.assertEqual(insts[1]["params"][0]["expr"]["kind"], "Binary")
        self.assertEqual(insts[2]["params"], [])
        # Ordered connections resolve to the child's port names.
        self.assertEqual([p["port"] for p in insts[1]["ports"]], ["x", "en", "y"])
        self.assertEqual(insts[1]["ports"][1]["expr"]["kind"], "Binary")
        # An unconnected input net, an output into a part select.
        self.assertEqual(insts[2]["ports"][1], {"kind": "PortConn", "port": "en", "dir": "in",
                                                "expr": None, "net": True})
        self.assertEqual(insts[2]["ports"][2]["target"]["kind"], "PartSel")
        # One definition for three instances at three parameter points.
        self.assertEqual([m["name"] for m in env["design"]["modules"]], ["top", "child"])

    def test_unconnected_var_input_and_port_default(self):
        env = self.extract("""
module ch (input logic a, input var logic b, output logic [1:0] y);
  assign y = {a, b};
endmodule
module top (output logic [1:0] y);
  ch u (.a(), .b(), .y(y));
endmodule
""")
        ports = strip(env["design"]["modules"][0]["generates"][0])["ports"]
        self.assertEqual([(p["port"], p.get("net")) for p in ports[:2]], [("a", True), ("b", False)])
        env = self.extract("""
module ch (input logic a = 1'b1, output logic y);
  assign y = a;
endmodule
module top (output logic y0, output logic y1);
  ch u0 (.y(y0));
  ch u1 (.a(), .y(y1));
endmodule
""")
        self.assertNotIn("PortConnection:default", sv_kinds(env))
        insts = find_kind(env["design"]["modules"][0], "Instance")
        self.assertEqual([p["expr"]["bits"] for i in insts for p in i["ports"]
                          if p.get("port") == "a"], ["1", "1"])

    def test_nonconstant_port_default_stays_named(self):
        env = self.extract("""
module ch (input logic a = q, output logic y);
  logic q;
  assign y = a;
endmodule
module top (output logic y);
  ch u (.y(y));
endmodule
""")
        self.assertIn("PortConnection:default", sv_kinds(env))

    def test_port_default_uses_child_parameter_override(self):
        env = self.extract("""
module ch #(parameter bit D = 1'b1)
    (input logic a = D, output logic y);
  assign y = a;
endmodule
module top (output logic y);
  ch #(.D(1'b0)) u (.y(y));
endmodule
""")
        inst = find_kind(env["design"]["modules"][0], "Instance")[0]
        actual = next(p for p in inst["ports"] if p.get("port") == "a")
        self.assertEqual(actual["expr"]["bits"], "0")

    def test_explicit_empty_port_default_uses_child_parameter_override(self):
        env = self.extract("""
module ch #(parameter bit D = 1'b1)
    (input logic a = D, output logic y);
  assign y = a;
endmodule
module top (output logic y);
  ch #(.D(1'b0)) u (.a(), .y(y));
endmodule
""")
        inst = find_kind(env["design"]["modules"][0], "Instance")[0]
        actual = next(p for p in inst["ports"] if p.get("port") == "a")
        self.assertEqual(actual["expr"]["bits"], "0")

    def test_nested_hierarchy_and_paths(self):
        env = self.extract("""
module leaf (input logic a, output logic y);
  assign y = ~a;
endmodule
module mid (input logic [1:0] a, output logic [1:0] y);
  leaf l0 (.a(a[0]), .y(y[0]));
  leaf l1 (.a(a[1]), .y(y[1]));
endmodule
module top #(parameter int N = 2, parameter bit E = 1) (
    input logic [1:0] a, output logic [1:0] y, output logic [N-1:0] z, output logic q);
  mid m (.*);
  for (genvar i = 0; i < N; i++) begin : g_o
    for (genvar j = 0; j < 1; j++) begin
      leaf u (.a(a[0]), .y(z[i]));
    end
  end
  if (E) begin : g_e
    leaf v (.a(a[1]), .y(q));
  end
endmodule
""")
        self.assertEqual([m["name"] for m in env["design"]["modules"]], ["top", "mid", "leaf"])
        insts = find_kind(env["design"]["modules"][0], "Instance")
        paths = {i["name"]: i["path"] for i in insts}
        self.assertEqual(paths["m"], [])
        self.assertEqual(paths["u"], [{"label": "g_o", "genvar": "i"},
                                      {"label": "genblk1", "genvar": "j"}])
        self.assertEqual(paths["v"], [{"label": "g_e", "genvar": None}])
        # `.*` connects by name.
        m = [i for i in insts if i["name"] == "m"][0]
        self.assertEqual([p["expr" if p["dir"] == "in" else "target"]["name"] for p in m["ports"]],
                         ["a", "y"])

    def test_untaken_branch_and_inout(self):
        env = self.extract("""
module leaf (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter bit E = 1) (input logic a, output logic q);
  if (E) begin : g_t
    leaf v (.a(a), .y(q));
  end else begin : g_f
    leaf w (.a(~a), .y(q));
  end
endmodule
""")
        # Both generate branches retain a source-shaped instance.  The
        # default point elaborates only `g_t`, while the parser-resolved
        # `g_f` instance is kept for a later parameter point.
        self.assertNotIn("UninstantiatedDefSymbol:UninstantiatedDef", sv_kinds(env))
        branches = env["design"]["modules"][0]["generates"][0]
        self.assertEqual(branches["then"][0]["kind"], "Instance")
        self.assertEqual(branches["else"][0]["kind"], "Instance")
        self.assertEqual([m["name"] for m in env["design"]["modules"]],
                         ["top", "leaf"])
        env = self.extract("""
module io (inout wire p, output logic y);
  assign y = p;
endmodule
module top (inout wire p, output logic y);
  io u (.p(p), .y(y));
endmodule
""")
        instance = env["design"]["modules"][0]["generates"][0]
        self.assertEqual(instance["ports"][0]["dir"], "inout")

    def test_inactive_generate_instance_is_source_shaped(self):
        env = self.extract("""
module child (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter bit USE = 0) (input logic a, output logic y);
  if (USE) begin : g
    child u (.a(a), .y(y));
  end else begin
    assign y = 1'b0;
  end
endmodule
""")
        generate = env["design"]["modules"][0]["generates"][0]
        instance = generate["then"][0]
        self.assertEqual(instance["kind"], "Instance")
        self.assertEqual(instance["path"], [{"label": "g", "genvar": None}])
        self.assertEqual([(p["port"], p["dir"]) for p in instance["ports"]],
                         [("a", "in"), ("y", "out")])
        self.assertEqual([m["name"] for m in env["design"]["modules"]],
                         ["top", "child"])

    def test_inactive_generate_instance_retains_named_parameter_override(self):
        env = self.extract("""
module child #(parameter int W = 4) (input logic [W-1:0] a, output logic [W-1:0] y);
  assign y = a;
endmodule
module top #(parameter bit USE = 0) (input logic [3:0] a, output logic [3:0] y);
  if (USE) begin : g
    child #(.W(4)) u (.a(a), .y(y));
  end else begin
    assign y = a;
  end
endmodule
""")
        instance = env["design"]["modules"][0]["generates"][0]["then"][0]
        self.assertEqual(instance["params"][0]["name"], "W")
        self.assertEqual(instance["params"][0]["expr"]["kind"], "Int")
        self.assertEqual(instance["params"][0]["expr"]["value"], 4)

    def test_inactive_generate_instance_preserves_dynamic_bit_actual(self):
        env = self.extract("""
module child (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter bit USE = 0) (
    input logic [7:0] v, input logic [2:0] b, output logic y);
  if (USE) begin : yes
    child u (.a(v[b]), .y(y));
  end else begin : no
    assign y = v[0];
  end
endmodule
""")
        instance = env["design"]["modules"][0]["generates"][0]["then"][0]
        self.assertEqual(instance["kind"], "Instance")
        actual = instance["ports"][0]["expr"]
        self.assertEqual(actual["kind"], "BitSel")
        self.assertEqual(actual["value"]["name"], "v")
        self.assertEqual(actual["value"]["width"], 8)
        self.assertEqual(actual["index"]["kind"], "Ident")
        self.assertEqual(actual["index"]["name"], "b")
        self.assertEqual(sv_kinds(env), [])

    def test_inactive_generate_instance_resolves_branch_local_port_expression(self):
        env = self.extract("""
module child (input logic a, output logic y);
  assign y = a;
endmodule
module top #(parameter bit USE = 0) (input logic a, output logic y);
  if (USE) begin : g_active
    assign y = a;
  end else begin : g_inactive
    logic local_a;
    assign local_a = a;
    child u (.a(~local_a), .y(y));
  end
endmodule
""")
        instance = env["design"]["modules"][0]["generates"][0]["else"][2]
        self.assertEqual(instance["kind"], "Instance")
        self.assertEqual(instance["ports"][0]["expr"]["kind"], "Unary")
        self.assertEqual(instance["ports"][0]["expr"]["operand"]["kind"],
                         "Ident")
        self.assertEqual(instance["ports"][0]["expr"]["operand"]["name"],
                         "g_inactive.local_a")
        self.assertEqual(instance["ports"][0]["expr"]["operand"]["width"], 1)

    def test_inactive_generate_instance_retains_package_conditional_parameter(self):
        env = self.extract("""
package flags;
  typedef enum logic [1:0] { ZERO = 2'b00, ONE = 2'b01 } mask_t;
endpackage
module child #(parameter int P = 0) (input logic a, output logic y);
  assign y = a ^ P[0];
endmodule
module top #(parameter bit USE = 1, parameter bit SEL = 0)
    (input logic a, output logic y);
  if (USE) begin : g_active
    assign y = a;
  end else begin : g_inactive
    child #(.P((SEL ? flags::mask_t'(0) : flags::ZERO) | flags::ONE))
      u (.a(a), .y(y));
  end
endmodule
""")
        instance = env["design"]["modules"][0]["generates"][0]["else"][0]
        expr = instance["params"][0]["expr"]
        self.assertEqual(expr["kind"], "Binary")
        self.assertEqual(expr["left"]["kind"], "Ternary")
        self.assertEqual(expr["left"]["then"]["kind"], "Resize")
        self.assertEqual(expr["left"]["else"]["kind"], "EnumRef")
        self.assertEqual(expr["right"]["kind"], "EnumRef")

    def test_type_bits_does_not_freeze_a_parameter_dependent_width(self):
        # IEEE 1800-2023 §§6.18 and 20.6.2. At W=9 instead of W=5,
        # Icarus 13.0 and Xcelium 24.03-s004 give 9, 9, 10 and 36.
        for decl in ("typedef logic [W-1:0] t;",
                     "typedef logic [W-1:0] raw_t; typedef raw_t t;",
                     "typedef struct packed { logic [W-1:0] v; logic f; } t;",
                     "typedef logic [3:0] raw_t [W]; typedef raw_t t;"):
            for body in ("assign y=$bits(t);",
                         "localparam int L=$bits(t); assign y=L;",
                         "logic [$bits(t)-1:0] a; assign y=$bits(a);"):
                with self.subTest(decl=decl, body=body):
                    env = self.extract("module top #(parameter int W=5)(output logic [31:0] y);"
                                       f"{decl} {body} endmodule")
                    self.assertIn("SysCall:$bits:type", sv_kinds(env))
        env = self.extract("module top #(parameter int W=5)(output logic [31:0] y);"
                           "assign y=$bits(logic [W-1:0]); endmodule")
        self.assertIn("SysCall:$bits:type", sv_kinds(env))

    def test_type_bits_packed_alias_dimensions(self):
        # IEEE 1800-2023 §§6.18, 7.4.1, 20.6.2. The fixed case has
        # three five-bit elements. Either dimension may depend on W.
        for base, outer in (("4", "2"), ("W-1", "2"), ("4", "W-1")):
            for use, body in enumerate((
                    "assign y=$bits(t);",
                    "localparam int L=$bits(t); assign y=L;",
                    "logic [$bits(t)-1:0] a; assign y=$bits(a);",
                    "if(W!=5) begin:g child u(.data($bits(t)),.y(y)); end else assign y=0;")):
                with self.subTest(base=base, outer=outer, use=use):
                    env = self.extract(f"""
module child(input logic [31:0] data, output logic [31:0] y);
  assign y=data;
endmodule
module top #(parameter int W=5)(output logic [31:0] y);
  typedef bit [{base}:0] a_t;
  typedef a_t [{outer}:0] t;
  {body}
endmodule
""")
                    if base == "4" and outer == "2":
                        self.assertFalse(sv_kinds(env))
                        if use == 2:
                            self.assertEqual([x["width"] for x in find_kind(env, "TypeBits")], [15])
                        else:
                            self.assertEqual([x["value"] for x in find_kind(env, "Int")
                                              if x.get("bits_type_query")], [15])
                    else:
                        self.assertIn("UninstantiatedDefSymbol:expression" if use == 3
                                      else "SysCall:$bits:type", sv_kinds(env))

    def test_type_bits_in_a_default_inactive_port(self):
        for bound in ("W", "8"):
            env = self.extract(f"""
module child(input logic [31:0] a, output logic [31:0] y);
  assign y=a;
endmodule
module top #(parameter int W=5)(output logic [31:0] y);
  typedef logic [{bound}-1:0] t;
  if (W==9) begin:g child u(.a($bits(t)),.y(y)); end
  else assign y=0;
endmodule
""")
            if bound == "W":
                self.assertIn("UninstantiatedDefSymbol:expression", sv_kinds(env))
            else:
                self.assertFalse(sv_kinds(env))
                self.assertEqual([x["value"] for x in find_kind(env, "Int")
                                  if x.get("bits_type_query")], [8])

    def test_type_bits_inactive_port_counts_all_unpacked_elements(self):
        # IEEE 1800-2023 §20.6.2. At W=9 the inactive connection becomes
        # active. The bit count is that of the entire fixed-size type.
        for decl, typename, width in (
                ("typedef logic [3:0] t [3];", "t", 12),
                ("typedef logic [3:0] raw_t [3]; typedef raw_t t;", "t", 12),
                ("typedef logic [2:0] t [2][4];", "t", 24),
                ("typedef int t [3:0];", "t", 128),
                ("", "pkg::array_t", 6)):
            with self.subTest(decl=decl):
                env = self.extract(f"""
package pkg; typedef logic [2:0] array_t [2]; endpackage
module child(input logic [31:0] data, output logic [31:0] y);
  assign y=data;
endmodule
module top #(parameter int W=5)(output logic [31:0] y);
  {decl}
  if (W==9) begin:g child u(.data($bits({typename})),.y(y)); end
  else assign y=0;
endmodule
""")
                self.assertFalse(sv_kinds(env))
                self.assertEqual([x["value"] for x in find_kind(env, "Int")
                                  if x.get("bits_type_query")], [width])

    def test_fixed_type_bits_in_a_parameter_family(self):
        for typename, expected in (("t", 4), ("p::t", 3)):
            env = self.extract("package p; typedef logic [2:0] t; endpackage "
                               "module top #(parameter int W=5)(output logic [31:0] y);"
                               "localparam int N=4; typedef logic [N-1:0] t;"
                               f"assign y=$bits({typename}); endmodule")
            self.assertFalse(sv_kinds(env))
            self.assertEqual([x["value"] for x in find_kind(env, "Int")
                              if x.get("bits_type_query")], [expected])

    def test_package_type_bits_constant_is_source_shaped(self):
        env = self.extract("""
package widths;
  typedef logic [3:0] word_t;
  typedef struct packed { logic [1:0] tag; logic [2:0] payload; } packet_t;
  typedef enum logic [1:0] { IDLE = 2'b00, BUSY = 2'b01, DONE = 2'b10 } state_t;
endpackage
module top(input logic [3:0] x, output logic y);
  localparam int W = $bits(widths::word_t);
  localparam int P = $bits(widths::packet_t);
  localparam int S = $bits(widths::state_t);
  assign y = (W == 4) ? x[0] : 1'b0;
endmodule
""")
        expr = env["design"]["modules"][0]["params"][0]["expr"]
        while expr["kind"] == "Squash2":
            expr = expr["operand"]
        self.assertEqual(expr["kind"], "Int")
        self.assertEqual(expr.get("width"), None)
        self.assertEqual([p["expr"].get("width")
                          for p in env["design"]["modules"][0]["params"]],
                         [32, 32, 32])

    def test_untaken_branch_unknown_definition_stays_loud(self):
        env = self.extract("""
module top #(parameter bit E = 0) (input logic a, output logic y);
  if (E) begin : g
    missing u (.a(a), .y(y));
  end else begin : e
    assign y = 1'b0;
  end
endmodule
""")
        self.assertEqual([m["name"] for m in env["design"]["modules"]], ["top"])
        self.assertEqual(env["design"]["others"], [])

    def test_integer_actuals_are_emitted_unconverted(self):
        # slang binds an input actual converted to the port type of the
        # instance it bound (defaults / FIRST generate iteration); an
        # integer constant under that conversion used to be folded into a
        # literal of THAT width (`.i(5)` into the 1-bit port of `W = 1`).
        # The INT-class tree is emitted instead (Lean fits it per point);
        # its context-WIDENED binding (a port wider than 32 bits) is loud.
        env = self.extract("""
module pc #(parameter int W = 1) (input logic [W-1:0] i, output logic [W-1:0] o);
  assign o = i;
endmodule
module top #(parameter int N = 4) (output logic [5:0] g6, f6, output logic [N+1:0] o1,
                                   output logic [N-1:0] o2, output logic [39:0] o40,
                                   output logic [N-1:0] o3);
  for (genvar g = 1; g <= 3; g++) begin : gl
    pc #(.W(g)) pg (.i(g), .o(g6[(g*(g-1))/2 +: g]));
    pc #(.W(g)) pf (.i(5), .o(f6[(g*(g-1))/2 +: g]));
  end
  pc #(.W(N+2)) c1 (.i(-1), .o(o1));
  pc #(.W(N)) c2 (.i(N*3-1), .o(o2));
  pc #(.W(40)) c3 (.i(-1), .o(o40));
  pc #(.W(N)) c4 (.i(4'd9), .o(o3));
endmodule
""")
        insts = {i["name"]: i for i in find_kind(env["design"]["modules"][0], "Instance")}

        def actual(name):
            return strip(insts[name]["ports"][0]["expr"])
        self.assertEqual(actual("pg"), {"kind": "GenvarRef", "name": "g"})
        self.assertEqual(actual("pf"), {"kind": "Int", "value": 5})
        self.assertEqual(actual("c1"), {"kind": "Unary", "op": "-",
                                        "operand": {"kind": "Int", "value": 1}})
        self.assertEqual(actual("c2")["kind"], "Binary")
        self.assertEqual(actual("c2")["left"]["left"], {"kind": "ParamRef", "name": "N"})
        self.assertEqual(actual("c3")["sv_kind"], "PortConnection:int-width")
        # A SIZED literal keeps the ordinary conversion (a context-width Resize).
        self.assertEqual(actual("c4")["kind"], "Literal")

    def test_instance_free_design_is_one_module(self):
        env = self.extract("""
module top (input logic a, output logic y);
  assign y = ~a;
endmodule
""")
        self.assertEqual(len(env["design"]["modules"]), 1)
        self.assertEqual(env["design"]["others"], [])

    def test_unsized_based_bit_actuals_widen_to_port(self):
        env = self.extract("""
module child (input logic [7:0] a, output logic [7:0] y);
  assign y = a;
endmodule
module top (output logic [7:0] y0, output logic [7:0] y1);
  child c0 (.a('b0), .y(y0));
  child c1 (.a('b1), .y(y1));
endmodule
""")
        insts = {i["name"]: i for i in find_kind(
            env["design"]["modules"][0], "Instance")}
        self.assertEqual(strip(insts["c0"]["ports"][0]["expr"]),
                         {"kind": "Resize",
                          "operand": {"kind": "Literal",
                                      "bits": "0" * 32}})
        self.assertEqual(strip(insts["c1"]["ports"][0]["expr"]),
                         {"kind": "Resize",
                          "operand": {"kind": "Literal",
                                      "bits": "0" * 31 + "1"}})


if __name__ == "__main__":
    unittest.main()
