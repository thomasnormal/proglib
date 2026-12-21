#!/usr/bin/env python3
"""Report the constructs emitted by canonical E's SystemVerilog loader.

This instrument deliberately does not reimplement admission rules.  A
generated Lean probe runs ``load_design_sv2`` and ``instantiateCoreMem`` on
the envelope.  Rows are taken from the resulting ``CoreMemDesign``.  A design
that the loader refuses produces one refusal row, preserving the exact
loader message.  The loaded instance has no source-level inactive branches,
so this census reports ``NOT REACHED=0`` and does not invent reachability
statuses from envelope syntax.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from typing import Any


SCHEMA = "sv-core-census/loader-1"
STATUSES = ("ADMITTED", "REFUSED", "NOT REACHED")
ROOT = Path(__file__).resolve().parents[2]


def _envelope(path: Path) -> tuple[str, list[int]]:
    data = json.loads(path.read_text())
    if data.get("schema_version") != "sv-0.2":
        raise ValueError("envelope must be an sv-0.2 document")
    modules = data.get("design", {}).get("modules", [])
    if not modules or not isinstance(modules[0], dict):
        raise ValueError("envelope design.modules must contain the top module")
    params = modules[0].get("params", [])
    args: list[int] = []
    for param in params:
        if param.get("kind") != "ParameterDecl":
            continue
        value = param.get("resolved")
        if not isinstance(value, int):
            raise ValueError("loader census needs resolved parameter metadata")
        args.append(value)
    top = data.get("top")
    if not isinstance(top, str):
        raise ValueError("envelope top must be a string")
    return top, args


def _source_lines(path: Path) -> tuple[dict[str, int], list[int]]:
    """Read source spans from the approved parser envelope.

    The census never re-parses SystemVerilog.  Generated declarations and
    processes have no direct source span and therefore remain unlocated.
    """
    data = json.loads(path.read_text())
    modules = data.get("design", {}).get("modules", [])
    if not modules or not isinstance(modules[0], dict):
        return {}, []
    module = modules[0]

    def line(node: Any) -> int | None:
        span = node.get("span") if isinstance(node, dict) else None
        value = span.get("line") if isinstance(span, dict) else None
        return value if isinstance(value, int) else None

    decl_lines = {
        decl["name"]: source_line
        for decl in module.get("decls", [])
        if isinstance(decl, dict)
        and isinstance(decl.get("name"), str)
        and (source_line := line(decl)) is not None
    }
    decl_lines.update({
        port["name"]: source_line
        for port in module.get("ports", [])
        if isinstance(port, dict)
        and isinstance(port.get("name"), str)
        and (source_line := line(port)) is not None
    })
    process_lines = [
        source_line
        for process in module.get("processes", [])
        if isinstance(process, dict)
        and (source_line := line(process)) is not None
    ]
    return decl_lines, process_lines


def _probe(path: Path, args: list[int]) -> str:
    resolved = path.resolve()
    try:
        source_path = resolved.relative_to(ROOT).as_posix()
    except ValueError:
        # Pinned third-party envelopes are often kept in the lane scratch
        # area.  The loader accepts an absolute path, and the census must not
        # require copying a generated envelope into the repository.
        source_path = resolved.as_posix()
    literal_args = " ".join(str(value) for value in args)
    source = f'''import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 core from "{source_path}"
def procKind : CoreMemProc → String
  | .edge _ => "edge"
  | .assign _ _ => "assign"
  | .primitive op _ _ => "primitive:" ++ op
  | .initial _ => "initial"
  | .comb _ => "always_comb"
  | .implicit _ => "always @*"
  | .event events _ => "always event (" ++ toString events.length ++ ")"
  | .latch _ => "always_latch"
  | .unsupported kind text => "REFUSED " ++ kind ++ " " ++ text
def procRows : Nat → List CoreMemProc → List String
  | _, [] => []
  | i, p :: rest => ("PROC " ++ toString i ++ " " ++ procKind p) :: procRows (i + 1) rest
def rows (d : CoreMemDesign) : String :=
  let memories := d.memories.toList.map (fun m => "MEM " ++ m.source.name)
  let decls := d.scalar.decls.toList.map (fun decl => "DECL " ++ decl.name)
  let processes := procRows 0 d.processes.toList
  let schedule := d.scheduleObligations.map (fun o => "SCHED " ++ o.kind ++ " " ++ o.signal)
  String.intercalate "\\n" (memories ++ decls ++ processes ++ schedule)
#eval match core.e {literal_args} with
  | .ok d => "OK\\n" ++ rows d
  | .timeout => "TIMEOUT"
  | .unsupported message => "REFUSED\\n" ++ message
'''
    tmpdir = Path(os.environ.get("TMPDIR", str(ROOT / ".lake" / "tmp")))
    tmpdir.mkdir(parents=True, exist_ok=True)
    probe = ROOT / ".lake" / f"core-census-{os.getpid()}.lean"
    probe.write_text(source)
    try:
        result = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=ROOT,
            env={**os.environ, "TMPDIR": str(tmpdir)},
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
            timeout=900,
        )
    finally:
        probe.unlink(missing_ok=True)
    if result.returncode:
        refused = " REFUSED — "
        lines = result.stdout.splitlines()
        for index, line in enumerate(lines):
            marker_index = line.find(refused)
            if marker_index < 0:
                continue
            message_lines = [line[marker_index + len(refused):]]
            for continuation in lines[index + 1:]:
                if "error(" in continuation:
                    break
                message_lines.append(continuation)
            return "REFUSED\n" + "\n".join(message_lines).strip()
        raise RuntimeError(result.stdout)
    for line in reversed(result.stdout.splitlines()):
        if line.startswith('"') and line.endswith('"'):
            return json.loads(line)
    raise RuntimeError("loader probe produced no result\n" + result.stdout)


def census(path: Path) -> dict[str, Any]:
    top, args = _envelope(path)
    decl_lines, process_lines = _source_lines(path)
    output = _probe(path, args)
    rows: list[dict[str, Any]] = []
    if output == "TIMEOUT":
        rows.append({"module": top, "category": "design", "kind": "loader",
                     "name": top, "status": "REFUSED",
                     "requirement": "loader returned timeout"})
    elif output.startswith("REFUSED\n"):
        rows.append({"module": top, "category": "design", "kind": "loader",
                     "name": top, "status": "REFUSED",
                     "requirement": output.split("\n", 1)[1]})
    elif output.startswith("OK\n"):
        for line in output.splitlines()[1:]:
            fields = line.split(" ", 2)
            if fields[0] == "SCHED" and len(fields) == 3:
                # An open schedule obligation (issue 13): the design is
                # admitted, and its schedule independence is not established.
                rows.append({"module": top, "category": "schedule_obligation",
                             "kind": fields[1], "name": fields[2], "status": "ADMITTED",
                             "requirement": "schedule independence not established: "
                                            + fields[1] + ", " + fields[2]})
                continue
            if len(fields) == 2:
                kind, name = fields
                detail = "memory" if kind == "MEM" else "declaration"
            elif len(fields) == 3:
                kind, name, detail = fields
            else:
                raise RuntimeError("malformed loader row: " + line)
            category = {
                "MEM": "memory",
                "DECL": "declaration",
                "PROC": "process",
            }.get(kind)
            if category is None:
                raise RuntimeError("unknown loader row: " + line)
            status = "REFUSED" if detail.startswith("REFUSED ") else "ADMITTED"
            requirement = detail.removeprefix("REFUSED ") if status == "REFUSED" else "emitted by CoreMemDesign"
            if kind == "PROC" and detail.startswith("assign"):
                category = "continuous_assign"
            rows.append({"module": top, "category": category, "kind": detail.split(" ", 1)[0],
                         "name": name,
                         "status": status, "requirement": requirement})
    else:
        raise RuntimeError("unknown loader result: " + output)
    for row in rows:
        source_line: int | None = None
        if row["category"] in {"memory", "declaration"}:
            source_line = decl_lines.get(row["name"])
        elif row["category"] in {"process", "continuous_assign"}:
            try:
                process_index = int(row["name"])
            except ValueError:
                process_index = -1
            if 0 <= process_index < len(process_lines):
                source_line = process_lines[process_index]
        if source_line is not None:
            row["source_line"] = source_line
    counts = {status: sum(row["status"] == status for row in rows) for status in STATUSES}
    return {
        "schema": SCHEMA,
        "top": top,
        "envelope_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "counts": counts,
        "refused": counts["REFUSED"],
        "not_reached": counts["NOT REACHED"],
        "remaining": counts["REFUSED"] + counts["NOT REACHED"],
        "rows": rows,
    }


def self_test() -> None:
    """Exercise the loader-backed path on checked-in memory and process envelopes."""

    fixtures = [
        ROOT / "Examples/system-verilog/ff_one/cv32e40p_ff_one.sv.json",
        ROOT / "Examples/system-verilog/seq_mem/range_ff/range_ff.sv.json",
        ROOT / "Examples/system-verilog/seq_neg/overlap.sv.json",
        ROOT / "Examples/system-verilog/sem2/legacy_event_writer_race_e/legacy_event_writer_race_e.sv.json",
        ROOT / "Examples/system-verilog/seq_neg/untyped_child_override.sv.json",
        ROOT / "Examples/system-verilog/cores/darkriscv/darkriscv.sv.json",
    ]
    results = []
    for fixture in fixtures:
        result = census(fixture)
        results.append(result)
        if not result["rows"]:
            raise AssertionError("loader self-test emitted no rows")
        if result["remaining"] != result["refused"] + result["not_reached"]:
            raise AssertionError("loader census remaining count is inconsistent")
        if any(row["status"] == "NOT REACHED" for row in result["rows"]):
            raise AssertionError("loader census fabricated a reachability status")

    memory_result = results[1]
    categories = {row["category"] for row in memory_result["rows"]}
    expected = {"memory", "declaration", "process", "continuous_assign"}
    if not expected <= categories:
        raise AssertionError(
            "loader self-test did not exercise every emitted row category: "
            + repr(sorted(categories))
        )
    locations = {
        (row["category"], row["name"]): row.get("source_line")
        for row in memory_result["rows"]
    }
    expected_locations = {
        ("memory", "cells"): 6,
        ("declaration", "clk"): 3,
        ("declaration", "d"): 3,
        ("declaration", "q"): 4,
        ("process", "0"): 7,
        ("continuous_assign", "1"): 8,
    }
    if locations != expected_locations:
        raise AssertionError(
            "loader self-test lost parser source spans: " + repr(locations)
        )
    refusal_result = results[2]
    if refusal_result["counts"] != {"ADMITTED": 0, "REFUSED": 1, "NOT REACHED": 0}:
        raise AssertionError(
            "loader self-test refusal fixture changed: "
            + repr(refusal_result["counts"])
        )
    requirement = refusal_result["rows"][0]["requirement"]
    if "overlap" not in requirement and "written" not in requirement:
        raise AssertionError("loader self-test refusal lost its exact diagnostic")
    # Issue 13 (2026-11-30): the §4.7 preemption condition is an open schedule
    # obligation, no longer a load-time refusal; the census must report it.  Round 5:
    # the fixture is a design with a real open order (preempt_block_refuse has none under
    # the one obligation definition: its readers re-run, exemption E2).
    preemptive_result = results[3]
    if preemptive_result["counts"]["REFUSED"] != 0 or preemptive_result["counts"]["ADMITTED"] == 0:
        raise AssertionError(
            "loader self-test preemptive fixture changed: "
            + repr(preemptive_result["counts"])
        )
    preemptive_rows = [row for row in preemptive_result["rows"]
                       if row["category"] == "schedule_obligation"]
    observed_obligations = {
        (row["kind"], row["name"]) for row in preemptive_rows
    }
    required_obligations = {("Schedule:preemptive", "nxt")}
    if not required_obligations <= observed_obligations:
        raise AssertionError(
            "loader self-test lost the Schedule:preemptive obligation: "
            + repr(sorted(observed_obligations))
        )
    untyped_result = results[4]
    if untyped_result["counts"] != {"ADMITTED": 0, "REFUSED": 1, "NOT REACHED": 0}:
        raise AssertionError(
            "loader self-test untyped-child fixture changed: "
            + repr(untyped_result["counts"])
        )
    untyped_requirement = untyped_result["rows"][0]["requirement"]
    if "has no declared type" not in untyped_requirement or "6.20.2" not in untyped_requirement:
        raise AssertionError(
            "loader self-test lost the exact untyped-child diagnostic: "
            + repr(untyped_requirement)
        )
    dark_result = results[5]
    if dark_result["counts"] != {"ADMITTED": 0, "REFUSED": 1, "NOT REACHED": 0}:
        raise AssertionError(
            "DarkRISCV census wall changed: " + repr(dark_result["counts"])
        )
    dark_requirement = dark_result["rows"][0]["requirement"]
    if "Shift:invalid-compilation" not in dark_requirement:
        raise AssertionError(
            "DarkRISCV census lost its exact shift refusal: " + repr(dark_requirement)
        )
    print(
        "core_census --self-test ok: "
        f"{sum(result['counts']['ADMITTED'] for result in results)} admitted, "
        f"{sum(result['counts']['REFUSED'] for result in results)} refused"
    )


def _print(result: dict[str, Any]) -> None:
    print(f"top={result['top']}")
    for row in result["rows"]:
        location = f" line={row['source_line']}" if "source_line" in row else ""
        print(f"{row['status']:11} {row['module']} {row['category']:<18} {row['kind']} {row['name']}{location} :: {row['requirement']}")
    counts = result["counts"]
    print("counts: " + ", ".join(f"{status}={counts[status]}" for status in STATUSES)
          + f"; remaining={result['remaining']}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("envelope", type=Path, nargs="?")
    parser.add_argument("--json", dest="json_path", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    if args.self_test:
        if args.envelope is not None:
            parser.error("--self-test does not take an envelope")
        try:
            self_test()
        except (OSError, ValueError, RuntimeError, AssertionError) as exc:
            parser.error(str(exc))
        return 0
    if args.envelope is None:
        parser.error("an envelope is required unless --self-test is used")
    try:
        result = census(args.envelope)
    except (OSError, ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    if args.json_path is not None:
        args.json_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    _print(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
