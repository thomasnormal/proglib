#!/usr/bin/env python3
"""Testbench generator for the SV phase-2 (semantic tier) differential
harness (python3 / 3.9+).

Unlike M0's gen_tb.py, port widths are NOT read from the envelope (they are
symbolic there): the Lean runner (`runner2.lean`) elaborates the design at
the case's parameter values and reports `PORT <name> <dir> <width> <signed>` lines —
the single source of truth for widths — which diff_test2.py passes in here.

Same observation conventions as M0: each row drives data, waits, changes the
clock or reset, waits for the active edge and NBA settle, then prints
`CYCLE <k> <name>=%b ...` with hierarchical `dut.<name>` references.
Parameter overrides are emitted on the DUT
instantiation (`#(.LEN(32))`). The case may name its clock port (`"clock"`,
default `"clk"`); a DUT without that port still gets a pacing TB clock. Rows
whose input widths vary by parameter point may provide `stimulus_by_params`
using canonical keys such as `N=4`; the selected list is validated against
the runner's point-specific `PORT` widths.
"""

import json
import re


class TbError(Exception):
    pass


def edge_inputs_from_envelope(path, start_levels=None):
    """Return the edge inputs of the row protocol, in port order.

    Decided 2026-12-01 (issue 13): an EDGE INPUT is a signal that appears with
    an edge qualifier (posedge/negedge) in some event control; a signal named
    only in level event controls, `iff` guards or wait events is data and moves
    in the row's data update.  Its inactive level is the level its edge departs
    from (posedge 0, negedge 1), taken over ALL event controls naming it.  A
    signal named with both polarities has no inactive level: the row must
    declare its start level in `start_levels` ({"x": "0"}), else TbError.
    Each entry is (name, "posedge" | "negedge" | "level:0" | "level:1").  The
    definition is the kernel's (`CoreMemDesign.edgeInputLevels`, which the
    canonical-E runner prints as `EDGE` lines and diff_test2 passes to the
    testbench on that backend); this walk implements the same definition for
    the other backends: event signals of child instances are resolved through
    plain port connections to the top module's names, as the kernel's
    flattening does, and the order is the top module's port order.

    The envelope is the Slang AST output.  This walk deliberately examines
    only retained process nodes and never re-parses the source file.
    """
    start_levels = start_levels or {}
    with open(path, encoding="utf-8") as handle:
        envelope = json.load(handle)
    found = []
    port_order = []
    # The top module's input ports (None: not known for this envelope shape).
    # Only inputs are edge inputs: an internal signal under `edge` or both
    # polarities is driven inside the design and has no preamble (issue 13
    # round 4, the kernel's edgeInputLevels filters the same way).
    input_ports = set()

    def collect_ports(node):
        if isinstance(node, dict):
            if node.get("kind") == "Module":
                for port in node.get("ports", []):
                    if isinstance(port, dict) and isinstance(port.get("name"), str):
                        port_order.append(port["name"])
            for value in node.values():
                collect_ports(value)
        elif isinstance(node, list):
            for value in node:
                collect_ports(value)

    def add(name, edge):
        if isinstance(name, str) and name:
            found.append((name, {"pos": "posedge", "neg": "negedge"}.get(edge, edge)))

    def expression_signals(node):
        """Return input signals named by an event-control expression.

        Slang retains expression-shaped always_ff controls separately from
        AlwaysPosedge nodes.  The harness needs the source signal that the
        expression reads in order to drive the same edge protocol.  This
        walks the retained node and never reparses source text.
        """
        if not isinstance(node, dict):
            return []
        if node.get("kind") == "Ident":
            name = node.get("name")
            return [name] if isinstance(name, str) else []
        names = []
        for value in node.values():
            if isinstance(value, dict):
                children = expression_signals(value)
            elif isinstance(value, list):
                children = []
                for item in value:
                    children.extend(expression_signals(item))
            else:
                children = []
            for name in children:
                if name not in names:
                    names.append(name)
        return names

    def walk(node):
        if isinstance(node, dict):
            kind = node.get("kind")
            if kind == "AlwaysPosedge":
                edge = node.get("edge", "pos")
                add(node.get("clock"),
                    "negedge" if edge in ("neg", "negedge") else "posedge")
                if node.get("areset_n") is not None:
                    add(node["areset_n"], "negedge")
                if node.get("areset") is not None:
                    add(node["areset"], "posedge")
                if node.get("reset_n") is not None:
                    add(node["reset_n"], "negedge")
                if node.get("reset") is not None:
                    add(node["reset"], "posedge")
                for name in expression_signals(node.get("iff")):
                    add(name, "any")
                for name in expression_signals(node.get("reset_iff")):
                    add(name, "any")
            elif kind == "AlwaysFFExpr":
                edge = "negedge" if node.get("edge") in ("neg", "negedge") else "posedge"
                for name in expression_signals(node.get("expression")):
                    add(name, edge)
            elif kind == "AlwaysFFExprReset":
                clock_edge = "negedge" if node.get("clock_edge") in ("neg", "negedge") else "posedge"
                reset_edge = "negedge" if node.get("reset_edge") in ("neg", "negedge") else "posedge"
                for name in expression_signals(node.get("clock")):
                    add(name, clock_edge)
                for name in expression_signals(node.get("reset")):
                    add(name, reset_edge)
            elif kind == "AlwaysFFExprEvents":
                for event in node.get("events", []):
                    if isinstance(event, dict):
                        edge = "negedge" if event.get("edge") in ("neg", "negedge") else "posedge"
                        for name in expression_signals(event.get("expression")):
                            add(name, edge)
            elif kind == "AlwaysEvent":
                for event in node.get("events", []):
                    if isinstance(event, dict):
                        edge = event.get("edge", "any")
                        names = []
                        signal = event.get("signal")
                        if isinstance(signal, str):
                            names.append(signal)
                        names.extend(expression_signals(event.get("expr")))
                        names.extend(expression_signals(event.get("iff")))
                        for name in names:
                            add(name, edge)
            elif kind == "WaitEvent":
                edge = node.get("edge", "any")
                names = []
                signal = node.get("signal")
                if isinstance(signal, str):
                    names.append(signal)
                names.extend(expression_signals(node.get("expr")))
                for name in names:
                    add(name, edge)
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    design = envelope.get("design", envelope)
    modules = design.get("modules") if isinstance(design, dict) else None
    if isinstance(modules, list) and modules:
        by_name = {m.get("name"): m for m in modules if isinstance(m, dict)}
        top = by_name.get(envelope.get("top")) or modules[0]
        for port in top.get("ports", []):
            if isinstance(port, dict) and isinstance(port.get("name"), str):
                port_order.append(port["name"])
                if port.get("dir") == "in":
                    input_ports.add(port["name"])

        def instances(node, acc):
            if isinstance(node, dict):
                if node.get("kind") == "Instance":
                    acc.append(node)
                for value in node.values():
                    instances(value, acc)
            elif isinstance(node, list):
                for value in node:
                    instances(value, acc)
            return acc

        def visit(module, rename, depth):
            # rename: child-local name -> top-level name (None: the top itself).
            if depth > 32 or not isinstance(module, dict):
                return
            start = len(found)
            walk(module)
            local = found[start:]
            del found[start:]
            for name, edge in local:
                mapped = name if rename is None else rename.get(name)
                if mapped:
                    found.append((mapped, edge))
            for inst in instances(module, []):
                child_rename = {}
                for conn in inst.get("ports", []):
                    expr = conn.get("expr") if isinstance(conn, dict) else None
                    if isinstance(expr, dict) and expr.get("kind") == "Ident":
                        parent = expr.get("name")
                        mapped = parent if rename is None else rename.get(parent)
                        if mapped and isinstance(conn.get("port"), str):
                            child_rename[conn["port"]] = mapped
                visit(by_name.get(inst.get("module")), child_rename, depth + 1)

        visit(top, None, 0)
    else:
        collect_ports(design)
        walk(design)
    names = []
    for name, _edge in found:
        if name not in names and (not input_ports or name in input_ports):
            names.append(name)
    specs = []
    for name in names:
        # Every qualified event naming it; an `edge` (both) qualifier counts as
        # both polarities.
        pols = {edge for n, edge in found if n == name and edge != "any"}
        if not pols:
            continue  # level-only: data
        if pols in ({"posedge"}, {"negedge"}):
            specs.append((name, pols.pop()))
        elif name in start_levels and str(start_levels[name]) in ("0", "1"):
            specs.append((name, "level:%s" % start_levels[name]))
        else:
            raise TbError("edge input %r appears with both posedge and negedge (or with "
                          "`edge`), so it has no inactive level; the row must declare "
                          "start_levels" % name)
    order = {name: i for i, name in enumerate(port_order)}
    return sorted(specs, key=lambda item: (order.get(item[0], len(order)), names.index(item[0])))


def _port4(port):
    """Accept legacy three-field PORT tuples and signed-aware four-field ones."""
    return port if len(port) == 4 else (port[0], port[1], port[2], False)


def _decl(name, width):
    if width == 1:
        return "  logic %s;" % name
    return "  logic [%d:0] %s;" % (width - 1, name)


_ARRAY_NAME_RE = re.compile(r"^([^\[]+)((?:\[-?\d+\])+)$")


def _array_name(name):
    """Return ``(base, indices)`` for a flattened unpacked-cell name."""
    match = _ARRAY_NAME_RE.match(name)
    if match is None:
        return None
    return match.group(1), tuple(int(value) for value in
                                re.findall(r"\[(-?\d+)\]", match.group(2)))


def _array_groups(ports):
    """Group flattened one- or multi-dimensional ports back into arrays."""
    groups = {}
    for port in ports:
        name, direction, width, signed = _port4(port)
        parsed = _array_name(name)
        if parsed is not None:
            base, indices = parsed
            groups.setdefault(base, []).append(
                (indices, direction, width, signed))
    return groups


def _decl_port_groups(ports):
    groups = _array_groups(ports)
    emitted = set()
    lines = []
    for port in ports:
        name, _direction, width, signed = _port4(port)
        parsed = _array_name(name)
        if parsed is not None and parsed[0] in groups:
            base = parsed[0]
            if base in emitted:
                continue
            cells = groups[base]
            rank = len(cells[0][0])
            if (not rank or any(len(cell[0]) != rank for cell in cells)
                    or any((cell[1], cell[2], cell[3]) !=
                           (cells[0][1], cells[0][2], cells[0][3])
                           for cell in cells)):
                raise TbError("inconsistent flattened port array '%s'" % base)
            values = []
            for dimension in range(rank):
                ordered = []
                for cell in cells:
                    value = cell[0][dimension]
                    if value not in ordered:
                        ordered.append(value)
                if len(ordered) > 1:
                    step = ordered[1] - ordered[0]
                    if step not in (-1, 1) or any(
                            ordered[i] - ordered[i - 1] != step
                            for i in range(2, len(ordered))):
                        raise TbError("non-contiguous flattened port array '%s'" % base)
                values.append((ordered[0], ordered[-1]))
            if len({cell[0] for cell in cells}) != len(cells):
                raise TbError("duplicate flattened port cell in '%s'" % base)
            expected = 1
            for left, right in values:
                expected *= abs(right - left) + 1
            if expected != len(cells):
                raise TbError("sparse flattened port array '%s'" % base)
            sign = " signed" if cells[0][3] else ""
            dimensions = "".join(" [%d:%d]" % bounds for bounds in values)
            lines.append("  logic%s [%d:0] %s%s;" %
                         (sign, width - 1, base, dimensions))
            emitted.add(base)
        else:
            sign = " signed" if signed else ""
            if width == 1:
                lines.append("  logic%s %s;" % (sign, name))
            else:
                lines.append("  logic%s [%d:0] %s;" %
                             (sign, width - 1, name))
    return lines, groups


def _point_key(params):
    """Canonical key for a parameter-specific stimulus list."""
    return "(defaults)" if not params else ",".join(
        "%s=%d" % (name, value) for name, value in sorted(params.items()))


def stimulus_for_case(case):
    """Select the row stimulus, optionally by its integer parameter point."""
    by_point = case.get("stimulus_by_params")
    if by_point is None:
        return case["stimulus"]
    if not isinstance(by_point, dict):
        raise TbError("stimulus_by_params must be an object")
    key = _point_key(case.get("params", {}) or {})
    if key not in by_point:
        raise TbError("stimulus_by_params has no point '%s'" % key)
    return by_point[key]


def generate_tb2(mod_name, ports, case):
    """ports: list of (name, dir, width, signed) from the runner."""
    port_width = {p[0]: p[2] for p in ports}
    in_names = {p[0] for p in ports if p[1] == "in"}
    clock = case.get("clock", "clk")
    edge = case.get("clock_edge", "posedge")
    if edge not in ("posedge", "negedge"):
        raise TbError("clock_edge must be posedge or negedge")
    params = case.get("params", {}) or {}

    signals = case["signals"]
    stimulus = stimulus_for_case(case)
    if case.get("_edge_inputs_error"):
        raise TbError(case["_edge_inputs_error"])
    edge_specs = list(case.get("_edge_inputs", []))
    # The row clock is always driven by the testbench.  It is added here only
    # when the retained envelope did not contain an edge process for it.
    if not any(name == clock for name, _edge in edge_specs):
        edge_specs.append((clock, edge))
    # Preamble order = declaration (port) order, the kernel's order, also for a
    # row clock that no process names (issue 13 round 3, audit finding 5).
    port_rank = {_port4(p)[0]: i for i, p in enumerate(ports)}
    edge_specs.sort(key=lambda item: port_rank.get(item[0], len(port_rank)))
    edge_names = {name for name, _edge in edge_specs if name in in_names}

    for k, entry in enumerate(stimulus):
        for name, bits in entry.items():
            if name not in in_names:
                raise TbError("cycle %d: stimulus name '%s' is not an input port"
                              % (k, name))
            if name == clock:
                raise TbError("cycle %d: the clock is driven by the TB" % k)
            if len(bits) != port_width[name]:
                raise TbError("cycle %d: stimulus '%s' width %d != port width %d"
                              % (k, name, len(bits), port_width[name]))
            if any(c not in "01xz" for c in bits):
                raise TbError("cycle %d: stimulus '%s' has bad digit in %r"
                              % (k, name, bits))

    lines = []
    lines.append("// Auto-generated by harness/sv/gen_tb2.py -- case '%s', module '%s'."
                 % (case["name"], mod_name))
    lines.append("// Canonical output: 'CYCLE <k> <name>=<binary>...' per cycle,")
    lines.append("// sampled after the row's active edge and NBA settle.")
    lines.append("module tb;")
    lines.append("  logic %s;  // edge-controlled input starts at x" % clock)
    decl_lines, array_groups = _decl_port_groups(
        [p for p in ports if p[0] != clock])
    lines.extend(decl_lines)
    if params:
        ovr = ", ".join(".%s(%d)" % (k, v) for k, v in params.items())
        head = "  %s #(%s) dut (" % (mod_name, ovr)
    else:
        head = "  %s dut (" % mod_name
    emitted = set()
    connections = []
    for port in ports:
        name, _direction, _width, _signed = _port4(port)
        parsed = _array_name(name)
        if parsed is not None and parsed[0] in array_groups:
            base = parsed[0]
            if base in emitted:
                continue
            emitted.add(base)
            connections.append(".%s(%s)" % (base, base))
        else:
            connections.append(".%s(%s)" % (name, name))
    conns = ", ".join(connections)
    lines.append(head + conns + ");")
    lines.append("")
    lines.append("  integer cycle = 0;")
    fmt = "CYCLE %0d " + " ".join("%s=%%b" % n for n in signals)
    args = ", ".join(["cycle"] + ["dut.%s" % n for n in signals])
    lines.append("  initial begin")
    # Inputs in an event control begin as x.  The preamble is a real sequence
    # of input events at nonzero times.  x->0 is negedge and x->1 is posedge
    # under IEEE 1800-2023 §9.4.2, so each assignment gets its own slot.
    lines.append("    #1;")
    for name, event_edge in edge_specs:
        if name not in in_names:
            continue
        if event_edge.startswith("level:"):
            inactive = "1'b" + event_edge[len("level:"):]
        else:
            inactive = "1'b1" if event_edge in ("negedge", "neg") else "1'b0"
        lines.append("    %s = %s;" % (name, inactive))
        lines.append("    #1;")
    for k, entry in enumerate(stimulus):
        lines.append("    // cycle %d" % k)
        # The row protocol (decided 2026-11-30): a row's data action is ONE
        # update -- the environment gives every data input its new value in a
        # single update event, then the design settles; clock and reset inputs
        # then move one at a time.  The consecutive blocking assignments below,
        # in one process with no delay between them, realise that single update
        # only because both pinned simulators run a process to its next timing
        # control without suspending it.  IEEE 1800-2023 §4.7 permits that but
        # does not require it; no oracle claim is made for a simulator that
        # would suspend between them (a woken always_comb could then see a
        # partial update).
        for name, bits in entry.items():
            if name in edge_names:
                continue
            lines.append("    %s = %d'b%s;" % (name, len(bits), bits))
        lines.append("    #1;")
        # Async resets and other edge inputs are driven in declaration/event
        # order, one action per time slot, before the selected clock edge.
        for name, _event_edge in edge_specs:
            if name == clock or name not in in_names or name not in entry:
                continue
            bits = entry[name]
            lines.append("    %s = %d'b%s;" % (name, len(bits), bits))
            lines.append("    #1;")
        active_value = "1'b0" if edge == "negedge" else "1'b1"
        lines.append("    %s = %s;" % (clock, active_value))
        lines.append("    #1;")
        lines.append('    $display("%s", %s);' % (fmt, args))
        lines.append("    cycle = cycle + 1;")
        inactive_value = "1'b1" if edge == "negedge" else "1'b0"
        lines.append("    %s = %s;" % (clock, inactive_value))
        lines.append("    #1;")
    lines.append("    $finish;")
    lines.append("  end")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def generate_multi_tb2(mod_name, ports, case):
    """Generate a testbench for an instant-list multi-clock row.

    Clocks start at x and are driven low by a nonzero-time preamble.  An
    instant changes its data inputs, raises exactly the listed clocks at one
    timestamp, samples after NBA settling, then lowers them in their own slot.
    Inputs are changed before the instant, and a clock's own input is never
    supplied by the row.
    """
    port_width = {p[0]: p[2] for p in ports}
    in_names = {p[0] for p in ports if p[1] == "in"}
    clock_names = {p[0] for p in ports if p[1] == "in" and p[0] in
                   {r for instant in case["instants"] for r in instant["rises"]}}
    if not clock_names:
        raise TbError("multi-clock row has no rising clock")
    signals = case["signals"]
    for k, instant in enumerate(case["instants"]):
        rises = set(instant["rises"])
        if not rises.issubset(clock_names):
            raise TbError("instant %d names a non-clock rise" % k)
        inputs = instant.get("inputs", {})
        for name, bits in inputs.items():
            if name not in in_names or name in clock_names:
                raise TbError("instant %d has invalid input '%s'" % (k, name))
            if len(bits) != port_width[name] or any(c not in "01xz" for c in bits):
                raise TbError("instant %d input '%s' has wrong bits" % (k, name))
    lines = ["// Auto-generated multi-clock instant-list testbench.", "module tb;"]
    for name in sorted(clock_names):
        lines.append("  logic %s;" % name)
    decl_lines, array_groups = _decl_port_groups(
        [p for p in ports if p[0] not in clock_names])
    lines.extend(decl_lines)
    params = case.get("params", {}) or {}
    if params:
        ovr = ", ".join(".%s(%d)" % (k, v) for k, v in params.items())
        head = "  %s #(%s) dut (" % (mod_name, ovr)
    else:
        head = "  %s dut (" % mod_name
    emitted = set()
    conns = []
    for port in ports:
        name = port[0]
        parsed = _array_name(name)
        if parsed is not None and parsed[0] in array_groups:
            if parsed[0] in emitted:
                continue
            emitted.add(parsed[0])
            conns.append(".%s(%s)" % (parsed[0], parsed[0]))
        else:
            conns.append(".%s(%s)" % (name, name))
    lines.append(head + ", ".join(conns) + ");")
    lines.append("  initial begin")
    lines.append("    #1;")
    for name in sorted(clock_names):
        lines.append("    %s = 1'b0;" % name)
        lines.append("    #1;")
    for k, instant in enumerate(case["instants"]):
        for name, bits in instant.get("inputs", {}).items():
            lines.append("    %s = %d'b%s;" % (name, len(bits), bits))
        lines.append("    #1;")
        for name in sorted(set(instant["rises"])):
            lines.append("    %s = 1'b1;" % name)
        lines.append("    #1;")
        fmt = "CYCLE %d " % k + " ".join("%s=%%b" % n for n in signals)
        args = ", ".join("dut.%s" % n for n in signals)
        lines.append('    $display("%s", %s);' % (fmt, args))
        for name in sorted(set(instant["rises"])):
            lines.append("    %s = 1'b0;" % name)
        lines.append("    #1;")
    lines.extend(["    $finish;", "  end", "endmodule"])
    return "\n".join(lines) + "\n"
