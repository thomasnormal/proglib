#!/usr/bin/env python3
"""SV phase-2 (semantic tier) differential harness: `run2` vs real simulators.

The sv-0.2 twin of diff_test.py. Per case in harness/sv/cases2.json:

  1. run the Lean side FIRST (`lake env lean --run harness/sv/runner2.lean`):
     it parses the symbolic envelope, replays the crossCheck gate,
     instantiates `Design2` at the case's parameter values, reports the
     elaborated `PORT` widths (the TB's single source of truth) and the
     `CYCLE` trace under σ;
  2. generate a testbench (gen_tb2.py) against the DUT's real source file
     (`Examples/system-verilog/<example>/<top>.sv`) with the case's
     parameter overrides, run it under the selected simulator(s);
  3. diff CYCLE lines. A case passes iff every exercised simulator's trace
     equals the Lean trace for some schedule in `accept_sigmas`
     (default: `["src"]`).

Lean backends are `run2`, E-core-0 (`e0`), and E-core-1 (`e1`).  The latter
retains positive-edge `always_ff`/plain `always` bodies and executes the
Active/NBA slot loop.  Simulator backends are Xcelium `xrun`, Icarus
`iverilog`/`vvp`, and an explicit opt-in
Verilator `--sim verilator` backend. Default `--sim auto` retains the pinned
Xcelium/Icarus selection; Verilator is never silently added to that default.
Cases with `"xrun_only": true` skip Icarus (it cannot parse `case … inside`),
and cases with `"verilator_only": true` run only when that explicit backend is
selected. With no simulator at all: SKIP, exit 0.

Usage: python3 harness/sv/diff_test2.py [--sim {auto,xrun,iverilog,verilator,both}]
                                        [--case NAME] [--workdir DIR] [--keep]
A case with a `"refusal"` field (a refusal kind such as
`"ConversionExpression:signed-constant"`) is a LOUD-REFUSAL row: the model
must REFUSE the design at the case's parameters — the runner exits nonzero —
and the kind must appear in the runner's error or among the envelope's
`Unsupported` kinds. No simulator runs; the row is counted as a refusal,
never as a verified match, and a model that runs is a failure.
Rows with `"canonical_e_default": true` select the existing canonical-E
runner on the default backend, preserving admission for source-shaped rows
that the retiring run2 route refuses. The marker is per-row so ordinary
run2 refusal records remain unchanged.
Exact documented simulator disagreements are checked against both complete
traces and all bound inputs, and counted separately from verified matches.
Changed or resolved disagreements require review and remain hard failures.
Source-bound tool limitations are reported separately as unavailable coverage.
With a requested simulator available, exit 0 requires no failed cases and at
least one verified case, exact documented disagreement, loud refusal or
schedule-obligation row.

SCHEDULE STATUS (issue 13, decided 2026-11-30/12-01): "verified" needs a
discharged schedule status, and no canonical-E status can be discharged yet, so
on `--backend ecanon` NO row is verified.  The runner prints `STATUS` and one
`OBLIGATION <label> <signal>` line per schedule obligation (one per open-order pair
of processes outside the exemptions E1-E3, issue 13 round 5); a row whose
trace matches every simulator is printed `MATCH (executor order; schedule not
established; ...)`, and the summary counts these rows and, separately, the ones
with an obligation.  A row may name `ecanon_obligation`: on `--backend ecanon`
it is then a simulator row that must report that obligation.  Rows follow the
row protocol of gen_tb2.py (a row's data action is one update; see the comment
there for what the generated testbench does and does not claim).

RACE ROWS (issue 13 round 4): a row with `schedule_race` is a design whose order
the standard leaves open (§4.7).  It pins the obligations that name the race
(kind and signal, which the runner must report) and the executor's own trace;
a simulator taking another order is printed OPEN RACE and is neither a match nor
a failure.  An empty obligation list is not proof of race-freedom.  The
canonical-E schedule battery (`--cases harness/sv/schedule_battery.json
--backend ecanon`) is made of such rows and of ordinary rows.

THE MULTI-POINT CROSS-CHECK (`--xcheck`, DEFAULT ON; round 3 CX,
`LeanModels/Sv/Probe2.lean`): every row with parameter overrides is also
checked for default-point folds. Per envelope, the extractor re-runs at
every row point of that envelope (`extract.py --probe-points`, into the
work dir — the committed envelope is never touched, and the fresh
default-point envelope must be byte-identical to it, else `XCHECK-STALE`);
the runner then compares the envelope instantiated at the row's point with
slang's own extraction AT that point (`runner2.lean … <probes.json>`).
A difference between two values, a refusal, or slang's metadata/errors at
the point is `XCHECK-FAIL`, a FAILED case, whatever the simulators say. An
`UNCONFIRMED` verdict (the designs are equal except where one side refuses:
slang's tree at the point holds a construct the extractor does not admit)
passes only when every simulator then matches the model at this very point
(`xcheck:UNCONFIRMED, simulator-verified`, counted separately); on a
loud-refusal row the verdict is printed and the row still counts as a
refusal (both outcomes are loud). Envelopes whose sources are not on
this machine report `XCHECK-UNAVAILABLE` (counted, not verified).
`--no-xcheck` turns it off. The extractor runs under `$SV_EXTRACT_PYTHON`
(default: `python3.12` when on PATH, else this interpreter).

XCELIUM IS THE REFERENCE, AS PINNED DATA (`--golden`, DEFAULT OFF): Xcelium is
the reference simulator for ls-sv but is not available everywhere, so its
traces are pinned in `harness/sv/xcelium_golden.json` (captured by
`harness/sv/xcelium_batch.py`, keyed by a content hash of the DUT source, the
testbench, the parameter overrides and the row name; docs/sv-xcelium-reference.md).
With `--golden [PATH]` every simulated row, after its normal checks, is also
compared with its pinned Xcelium trace -- no Xcelium (and, with `--sim` naming
an absent simulator, no simulator at all) is needed -- and reports one of
`XREF-MATCH`, `XREF-DIFF` (the model is suspect), `XREF-STALE` (the sources
changed since the pin: a warning), `XREF-NONE` (no usable pinned trace), plus
totals. `XREF-DIFF` leaves the exit code alone unless `--golden-strict`.
A row whose `oracle_disagreement` names Xcelium (`"sim": "xcelium"`, round 6:
a departure of the reference from IEEE 1800-2023 11.5.1 that cannot be refused
statically) reports `XREF-DECLARED` when the pinned trace and the model trace
are exactly the recorded ones -- counted apart from `XREF-MATCH`, never a
match, and not an `XREF-DIFF` -- and FAILS the run when the departure is
resolved or has changed (the same alarms an Icarus declaration has).
"""

import argparse
import atexit
import glob
import json
import os
import select
import shutil
import subprocess
import sys
import tempfile
import time

HARNESS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HARNESS_DIR))
CASES_JSON = os.path.join(HARNESS_DIR, "cases2.json")
RUNNER = os.path.join("harness", "sv", "runner2.lean")
RUNNER_MEM = os.path.join("harness", "sv", "runner_mem2.lean")
RUNNER_E0 = os.path.join("harness", "sv", "runner_e0.lean")
RUNNER_E1 = os.path.join("harness", "sv", "runner_e1.lean")
RUNNER_ECANON = os.path.join("harness", "sv", "runner_ecanon.lean")

sys.path.insert(0, HARNESS_DIR)
import gen_tb2  # noqa: E402
import xcelium_golden  # noqa: E402
from oracle_disagreements import (HarnessError, SimulatorError, check_declaration_bindings,
                                 golden_disagreement, oracle_disagreement,
                                 oracle_unavailability, xcelium_unavailability,
                                 report_annotation)  # noqa: E402

# Lake owns dependency ordering and artifact traces for these runner imports.
SV_LEAN_MODULES = ["Basic", "Ast", "Semantics", "Obs", "Sem2", "CombGuard2",
                   "Param", "Param2", "Hier2", "Probe2", "RangeGuard2", "CombAlias2",
                   "ClockGuard2", "Ingest2", "PreemptGuard2",
                   "MemPreemptGuard", "Kernel.CoreMemExec"]

SIGMA_NAMES = ("src", "rev")

# The refusal registry keeps the short tag, while Slang's envelope node uses
# the full parser-node name for this connection shape.
REFUSAL_KIND_ALIASES = {
    "PortConn:net-width": ("PortConn:net-width", "PortConnection:net-width"),
    "Initial:runtime": ("Initial:runtime", "T2:Initial"),
}


def run_cmd(cmd, cwd, timeout):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, universal_newlines=True,
                          timeout=timeout)


# Keep one Lean interpreter alive for the ordinary run2 rows.  Starting
# `lake env lean --run` for every row repeated the same import/elaboration
# startup and made the full phase scale with the number of cases.  The runner
# server accepts one tab-separated invocation at a time and emits a status
# marker after that invocation, so the existing per-row comparison code keeps
# its ordering and error handling.
_LEAN_SERVERS = {}


class _RunnerServerError(HarnessError):
    """A server row failed, while preserving its emitted diagnostic lines."""

    def __init__(self, status, lines):
        self.output = "\n".join(lines)
        super().__init__("runner2 failed (%d):\n%s" %
                         (status, "\n".join(lines[-200:])))


def _stop_lean_servers():
    for proc in _LEAN_SERVERS.values():
        if proc.poll() is not None:
            continue
        try:
            proc.stdin.close()
        except (BrokenPipeError, OSError):
            pass
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
    _LEAN_SERVERS.clear()


atexit.register(_stop_lean_servers)


def _run_lean_server(envelope, case_name, sigma, probes, runner):
    proc = _LEAN_SERVERS.get(runner)
    if proc is None or proc.poll() is not None:
        proc = subprocess.Popen(
            ["lake", "env", "lean", "--run", runner, "--server"],
            cwd=REPO, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, bufsize=1)
        _LEAN_SERVERS[runner] = proc
    fields = [os.path.abspath(envelope), CASES_JSON, case_name, sigma]
    if probes is not None:
        fields.append(os.path.abspath(probes))
    try:
        proc.stdin.write("\t".join(fields) + "\n")
        proc.stdin.flush()
    except (BrokenPipeError, OSError) as exc:
        _LEAN_SERVERS.pop(runner, None)
        raise HarnessError("runner server stopped before request: %s" % exc)
    lines = []
    deadline = time.monotonic() + 900
    status = None
    while status is None:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            proc.terminate()
            _LEAN_SERVERS.pop(runner, None)
            raise HarnessError("runner server timed out")
        ready, _, _ = select.select([proc.stdout], [], [], remaining)
        if not ready:
            proc.terminate()
            _LEAN_SERVERS.pop(runner, None)
            raise HarnessError("runner server timed out")
        line = proc.stdout.readline()
        if line == "":
            _LEAN_SERVERS.pop(runner, None)
            raise HarnessError("runner server exited before status marker")
        line = line.rstrip("\n")
        if line.startswith("SVBATCH-RECORD "):
            try:
                marker, rest = line.split(" ", 1)
                rc_text, payload = rest.split("\t", 1)
                status = int(rc_text)
            except ValueError:
                raise HarnessError("runner server emitted malformed record: %s" % line)
            lines.extend(payload.split("\x1f") if payload else [])
        else:
            lines.append(line)
    if status != 0:
        raise _RunnerServerError(status, lines)
    return lines


def ensure_oleans(verbose, backend="run2"):
    targets = ["LeanModels.Sv." + name.replace("/", ".") for name in SV_LEAN_MODULES]
    if backend == "e1":
        targets.extend(["LeanModels.Sv.Kernel.Core1Elab",
                        "LeanModels.Sv.Kernel.RunE1"])
    if verbose:
        print("  [olean] checking runner dependencies with Lake")
    p = run_cmd(["lake", "build", *targets], cwd=REPO, timeout=900)
    if p.returncode != 0:
        raise HarnessError("lake build failed for SV runner dependencies:\n%s\n%s"
                           % (p.stdout[-2000:], p.stderr[-2000:]))


def cycle_lines(text):
    return [ln.rstrip() for ln in text.splitlines() if ln.startswith("CYCLE ")]


def xcheck_lines(text):
    return [ln.rstrip() for ln in text.splitlines() if ln.startswith("XCHECK ")]


def obligation_lines(text):
    return [ln.rstrip() for ln in text.splitlines() if ln.startswith("OBLIGATION ")]


def edge_lines(text):
    """The canonical-E runner's `EDGE <name> <start level>` lines: the kernel's
    edge-input list of the row protocol, in preamble order (issue 13 round 3)."""
    out = []
    for ln in text.splitlines():
        if ln.startswith("EDGE "):
            parts = ln.split()
            if len(parts) == 3:
                out.append((parts[1], "level:" + parts[2]))
    return out


def check_race_row(case, race, backend, obligations, model_trace):
    """A canonical-E race row (issue 13 round 4): a design whose order the
    standard leaves open (IEEE 1800-2023 §4.7).  The row pins the schedule
    obligations that name the race (`obligations`: [[kind, signal], ...], each
    of which the runner must report) and the executor's own trace
    (`model_trace`, its CYCLE lines), so a change of either is reviewed.  The
    simulators then run as usual; one that takes another order is recorded as
    OPEN RACE, never as a match and never as a failure.  Raises HarnessError."""
    if backend != "ecanon":
        raise HarnessError("schedule_race rows are canonical-E rows: use --backend ecanon")
    if not isinstance(race, dict) or not race.get("obligations") or not race.get("reason"):
        raise HarnessError("schedule_race needs `obligations` and `reason`")
    got = {tuple(ln.split()[1:3]) for ln in obligations}
    missing = [tuple(o) for o in race["obligations"] if tuple(o) not in got]
    if missing:
        raise HarnessError("race row: expected schedule obligation(s) %s, got %s"
                           % (missing, obligations or "none"))
    if race.get("model_trace") != model_trace:
        raise HarnessError("race row: the executor trace changed; review the row\n  pinned: %s\n  now:    %s"
                           % (race.get("model_trace"), model_trace))


def run_lean(envelope, case_name, sigma, probes=None, xout=None, runner=RUNNER,
             obligations=None, edges=None):
    """`probes`: a probe sidecar path — the runner then prints the
    case point's `XCHECK` lines first, which are appended to `xout` (a
    list) even when the run itself fails.  `obligations`: a list that
    receives the canonical-E runner's `OBLIGATION <kind> <signal>` lines
    (open schedule obligations, issue 13)."""
    if runner in (RUNNER, RUNNER_ECANON):
        try:
            output = "\n".join(_run_lean_server(envelope, case_name, sigma,
                                                 probes, runner))
        except _RunnerServerError as exc:
            # Preserve the old per-process contract: probe lines are retained
            # even when the row itself is a loud refusal.
            if xout is not None:
                xout.extend(xcheck_lines(exc.output))
            raise
        return _parse_lean_output(output, xout, obligations, edges)
    cmd = ["lake", "env", "lean", "--run", runner, envelope,
           CASES_JSON, case_name, sigma]
    if probes is not None:
        cmd.append(probes)
    p = run_cmd(cmd, cwd=REPO, timeout=900)
    if xout is not None:
        xout.extend(xcheck_lines(p.stdout))
    if obligations is not None and p.returncode == 0:
        obligations.extend(obligation_lines(p.stdout))
    if edges is not None and p.returncode == 0:
        edges.extend(edge_lines(p.stdout))
    if p.returncode != 0:
        raise HarnessError("runner2 failed (%d):\n%s\n%s"
                           % (p.returncode, p.stdout[-2000:], p.stderr[-2000:]))
    return _parse_lean_output(p.stdout, None, None, None)


def _parse_lean_output(output, xout=None, obligations=None, edges=None):
    if xout is not None:
        xout.extend(xcheck_lines(output))
    if obligations is not None:
        obligations.extend(obligation_lines(output))
    if edges is not None:
        edges.extend(edge_lines(output))
    ports = []
    for ln in output.splitlines():
        if ln.startswith("PORT "):
            fields = ln.split()
            if len(fields) == 4:
                _, name, d, w = fields
                ports.append((name, d, int(w), False))
            else:
                _, name, d, w, signed = fields
                ports.append((name, d, int(w), signed == "signed"))
    return ports, cycle_lines(output)


def extractor_python():
    env = os.environ.get("SV_EXTRACT_PYTHON")
    if env:
        return env
    return shutil.which("python3.12") or sys.executable


def resolve_case_files(example, fbase, top):
    """Resolve a case's source and envelope without stopping the batch.

    The case's explicit file stem is authoritative.  Older rows can lack it
    while their example directory contains one unambiguous ``.sv.json``
    envelope whose stem differs from the module name.  That single candidate
    is safe to use because the envelope and source are paired by stem.  An
    ambiguous or missing directory remains a loud row error.
    """
    directory = os.path.join(REPO, "Examples", "system-verilog", example)
    stems = []
    for stem in (fbase, top):
        if stem not in stems:
            stems.append(stem)
    for stem in stems:
        source = os.path.join(directory, stem + ".sv")
        envelope = source + ".json"
        if os.path.isfile(source) and os.path.isfile(envelope):
            return source, envelope

    candidates = sorted(glob.glob(os.path.join(directory, "*.sv.json")))
    paired = [path for path in candidates
              if os.path.isfile(path[:-5])]
    if len(paired) == 1:
        envelope = paired[0]
        return envelope[:-5], envelope

    tried = ", ".join(stems)
    if paired:
        available = ", ".join(os.path.basename(path) for path in paired)
        raise HarnessError("ambiguous source/envelope for %s (tried %s; candidates %s)"
                           % (example, tried, available))
    raise HarnessError("source/envelope not found for %s (tried %s)"
                       % (example, tried))


def case_point(case):
    """The row's parameter overrides as `[(name, int)]`, or None when the
    row has none (or a non-integer one: the runner skips those too)."""
    params = case.get("params") or {}
    pt = []
    for k, v in sorted(params.items()):
        if isinstance(v, bool) or not isinstance(v, int):
            return None
        pt.append((k, v))
    return pt or None


def extractor_include_args(sources):
    """Make the source files' include roots explicit for the approved parser.

    Conformance sources commonly include a sibling header.  Slang's
    ``fromFiles`` does not inherit a testbench driver's search path, so the
    differential extractor must pass those roots itself.  The source text is
    still parsed by Slang, and no include is reconstructed here.
    """
    roots = []
    for source in sources:
        root = os.path.dirname(source) or "."
        if root not in roots:
            roots.append(root)
    return [arg for root in roots for arg in ("-I", root)]


def prepare_probes(cases, base, verbose):
    """Re-extract every envelope that a row with overrides uses, at all
    of its rows' points, into `base/xcheck/`. Returns `{envelope: (status,
    sidecar or detail)}` with status `ok` / `stale` / `unavailable` /
    `error`."""
    groups = {}
    for case in cases:
        if not case.get("xcheck", True):
            continue
        # The source-shaped memory runner is deliberately outside the
        # ordinary Design2/Probe2 comparison: an unpacked PDecl is a loud
        # `UnpackedDecl:memory` in that route.  Memory rows still get their
        # concrete Lean and simulator traces below; probing them through the
        # ordinary point extractor would report a false cross-check failure.
        if case.get("memory"):
            continue
        pt = case_point(case)
        if pt is None:
            continue
        fbase = case.get("file", case["top"])
        envelope = os.path.join(REPO, "Examples", "system-verilog",
                                case["example"], fbase + ".sv.json")
        pts = groups.setdefault(envelope, [])
        if pt not in pts:
            pts.append(pt)
    outdir = os.path.join(base, "xcheck")
    os.makedirs(outdir, exist_ok=True)
    result = {}
    for envelope, pts in groups.items():
        try:
            with open(envelope) as f:
                env = json.load(f)
            srcs = [s if isinstance(s, str) else s["path"] for s in env["source_files"]]
            if not all(os.path.exists(os.path.join(REPO, s)) for s in srcs):
                result[envelope] = ("unavailable", "sources not on this machine")
                continue
            out = os.path.join(outdir, os.path.relpath(envelope, REPO).replace(os.sep, "__"))
            spec = ";".join(",".join("%s=%d" % kv for kv in pt) for pt in pts)
            p = run_cmd([extractor_python(), os.path.join("extractors", "sv", "extract.py"),
                         "--allow-diagnostics", "--top", env["top"],
                         *extractor_include_args(srcs), *srcs, "-o", out, "--probe-points", spec],
                        cwd=REPO, timeout=900)
            if p.returncode != 0:
                result[envelope] = ("error", "extractor failed (%d): %s"
                                    % (p.returncode, p.stderr[-1500:]))
                continue
            with open(out, "rb") as f1, open(envelope, "rb") as f2:
                if f1.read() != f2.read():
                    result[envelope] = ("stale", "a fresh extraction of the envelope differs "
                                        "from the committed one (regenerate it)")
                    continue
            result[envelope] = ("ok", out[:-5] + ".probes.json")
            if verbose:
                print("  [xcheck] %s: %d point(s)" % (os.path.relpath(envelope, REPO), len(pts)))
        except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
            result[envelope] = ("error", "probe extraction failed: %s" % exc)
    return result


def prepare_retained_loops(cases, base, verbose):
    """Extract rows marked ``retain_loops`` into private envelopes.

    The committed envelope remains the default unrolled artifact; a retained
    row asks the same extractor for a temporary ``For`` envelope so the
    differential harness compares both representations against one source.
    """
    retained = {}
    outdir = os.path.join(base, "retained-loops")
    os.makedirs(outdir, exist_ok=True)
    for case in cases:
        if not case.get("retain_loops"):
            continue
        name = case["name"]
        fbase = case.get("file", case["top"])
        envelope = os.path.join(REPO, "Examples", "system-verilog",
                                case["example"], fbase + ".sv.json")
        try:
            with open(envelope) as handle:
                env = json.load(handle)
            sources = [s if isinstance(s, str) else s["path"]
                       for s in env["source_files"]]
            out = os.path.join(outdir, name + ".sv.json")
            p = run_cmd([extractor_python(), os.path.join("extractors", "sv", "extract.py"),
                         "--allow-diagnostics", "--top", env["top"],
                         *extractor_include_args(sources), *sources, "-o", out,
                         "--retain-loops"], cwd=REPO, timeout=900)
            if p.returncode != 0:
                raise HarnessError("retained-loop extraction failed for %s:\n%s\n%s"
                                   % (name, p.stdout[-2000:], p.stderr[-2000:]))
            retained[name] = out
            if verbose:
                print("  [retain-loops] %s" % name)
        except (OSError, ValueError, KeyError) as exc:
            raise HarnessError("retained-loop preparation failed for %s: %s" % (name, exc))
    return retained


def run_xcelium(dut_sv, tb_text, workdir):
    os.makedirs(workdir, exist_ok=True)
    tb_path = os.path.join(workdir, "tb.sv")
    with open(tb_path, "w") as f:
        f.write(tb_text)
    p = run_cmd([simulator_command("xrun"), "-sv", "-q", "-timescale", "1ns/1ns", dut_sv, tb_path],
                cwd=workdir, timeout=900)
    if p.returncode != 0:
        raise SimulatorError("xrun failed (%d) in %s:\n%s\n%s"
                             % (p.returncode, workdir, p.stdout[-3000:],
                                p.stderr[-2000:]), "compile", p)
    return cycle_lines(p.stdout)


def simulator_command(sim):
    """Return the simulator executable selected for the differential run."""
    if sim == "iverilog":
        return os.environ.get("SV_IVERILOG", "iverilog")
    if sim == "vvp":
        return os.environ.get("SV_VVP", "vvp")
    if sim == "xrun":
        return os.environ.get("SV_XRUN", "xrun")
    raise ValueError("unknown simulator %s" % sim)


def simulator_version(command, *args):
    """Return the first version line, or raise a harness error."""
    try:
        p = run_cmd([command, *args], cwd=REPO, timeout=30)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise HarnessError("could not query simulator version for %s: %s"
                           % (command, exc))
    if p.returncode != 0:
        raise HarnessError("simulator version command failed for %s (%d):\n%s\n%s"
                           % (command, p.returncode, p.stdout[-1000:], p.stderr[-1000:]))
    for line in (p.stdout + "\n" + p.stderr).splitlines():
        if line.strip():
            return line.strip()
    raise HarnessError("simulator version command returned no output for %s" % command)


def report_simulator_versions(sims):
    """Print the exact simulator pair used by this invocation."""
    for sim in sims:
        if sim == "iverilog":
            print("SIMULATOR iverilog: %s" %
                  simulator_version(simulator_command("iverilog"), "-V"))
            print("SIMULATOR vvp: %s" %
                  simulator_version(simulator_command("vvp"), "-V"))
        elif sim == "xrun":
            print("SIMULATOR xrun: %s" %
                  simulator_version(simulator_command("xrun"), "-version"))
        elif sim == "verilator":
            print("SIMULATOR verilator: %s" %
                  simulator_version("verilator", "--version"))


def run_iverilog(dut_sv, tb_text, workdir):
    os.makedirs(workdir, exist_ok=True)
    tb_path = os.path.join(workdir, "tb.sv")
    with open(tb_path, "w") as f:
        f.write(tb_text)
    sim_path = os.path.join(workdir, "sim")
    p = run_cmd([simulator_command("iverilog"), "-g2012", "-o", sim_path, tb_path, dut_sv],
                cwd=workdir, timeout=300)
    if p.returncode != 0:
        raise SimulatorError("iverilog failed (%d) in %s:\n%s\n%s"
                           % (p.returncode, workdir, p.stdout[-3000:],
                              p.stderr[-2000:]), "compile", p)
    p = run_cmd([simulator_command("vvp"), sim_path], cwd=workdir, timeout=900)
    if p.returncode != 0:
        raise SimulatorError("vvp failed (%d) in %s:\n%s\n%s"
                           % (p.returncode, workdir, p.stdout[-3000:],
                              p.stderr[-2000:]), "runtime", p)
    return cycle_lines(p.stdout)


def run_verilator(dut_sv, tb_text, workdir):
    """Run the opt-in Verilator host oracle on a timed generated testbench.

    Verilator's two-state data model is useful for fixed, known-value rows
    whose source syntax is rejected by Icarus (notably ``inside``).  It is
    deliberately explicit rather than part of ``--sim auto``; rows that use
    it carry ``verilator_only`` so a default run cannot mistake an unverified
    host oracle for the repository's normal Icarus/Xcelium evidence.
    """
    os.makedirs(workdir, exist_ok=True)
    tb_path = os.path.join(workdir, "tb.sv")
    with open(tb_path, "w") as f:
        f.write(tb_text)
    objdir = os.path.join(workdir, "obj")
    os.makedirs(objdir, exist_ok=True)
    p = run_cmd(["verilator", "--binary", "--timing", "-Wno-fatal",
                 "--top-module", "tb", "--Mdir", objdir, dut_sv, tb_path],
                cwd=workdir, timeout=900)
    if p.returncode != 0:
        raise SimulatorError("verilator failed (%d) in %s:\n%s\n%s"
                             % (p.returncode, workdir, p.stdout[-3000:],
                                p.stderr[-3000:]), "compile", p)
    executable = os.path.join(objdir, "Vtb")
    if not os.path.exists(executable):
        raise SimulatorError("verilator produced no tb executable in %s" % objdir,
                             "compile", p)
    p = run_cmd([executable], cwd=workdir, timeout=900)
    if p.returncode != 0:
        raise SimulatorError("Verilator tb failed (%d) in %s:\n%s\n%s"
                             % (p.returncode, workdir, p.stdout[-3000:],
                                p.stderr[-3000:]), "runtime", p)
    return cycle_lines(p.stdout)


def xcelium_declaration(case, dut_sv, envelope, tb, lean_by_sigma):
    """For `--golden`: the checker `Xref.check` calls for a row whose
    `oracle_disagreement` names Xcelium (`"sim": "xcelium"`). Given the pinned
    trace it is `golden_disagreement` -- the pin plays the simulator, so a
    resolved or changed departure raises `HarnessError`; given None (no usable
    pin: stale, absent or failed) it checks the input bindings alone."""
    with open(dut_sv, "rb") as handle:
        source_bytes = handle.read()
    with open(envelope, "rb") as handle:
        envelope_bytes = handle.read()

    def check(pinned):
        if pinned is None:
            return check_declaration_bindings(case, source_bytes, envelope_bytes, tb)
        return golden_disagreement(case, source_bytes, envelope_bytes, tb, pinned, lean_by_sigma)
    return check


def envelope_refusal_kinds(envelope):
    """Every `Unsupported` kind of an envelope (the extractor's refusals)."""
    found = set()

    def walk(node):
        if isinstance(node, dict):
            if node.get("kind") == "Unsupported" and isinstance(node.get("sv_kind"), str):
                found.add(node["sv_kind"])
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    with open(envelope) as handle:
        walk(json.load(handle))
    return found


def check_refusal(case, envelope, sigma, probes=None, xout=None, runner=RUNNER):
    """A loud-refusal row: `(True, detail)` when the runner refuses the
    case and names the expected kind (in its error or the envelope)."""
    kind = case["refusal"]
    aliases = REFUSAL_KIND_ALIASES.get(kind, (kind,))
    try:
        run_lean(envelope, case["name"], sigma, probes, xout, runner)
    except HarnessError as exc:
        envelope_kinds = envelope_refusal_kinds(envelope)
        if any(alias in str(exc) or alias in envelope_kinds for alias in aliases):
            return True, kind
        return False, "refused, but not for %s:\n%s" % (kind, exc)
    return False, "expected a loud refusal (%s); the model ran" % kind


def diff_traces(sim_lines, lean_lines):
    if sim_lines == lean_lines:
        return None
    msgs = []
    for i in range(max(len(sim_lines), len(lean_lines))):
        s = sim_lines[i] if i < len(sim_lines) else "<missing>"
        l = lean_lines[i] if i < len(lean_lines) else "<missing>"
        if s != l:
            msgs.append("  sim : %s\n  lean: %s" % (s, l))
            if len(msgs) >= 3:
                break
    return "\n".join(msgs)


def requested_simulators(requested):
    have_xrun = shutil.which(simulator_command("xrun")) is not None
    have_iv = (shutil.which(simulator_command("iverilog")) is not None
               and shutil.which(simulator_command("vvp")) is not None)
    have_verilator = shutil.which("verilator") is not None
    if requested == "xrun":
        return ["xrun"] if have_xrun else []
    if requested == "iverilog":
        return ["iverilog"] if have_iv else []
    if requested == "verilator":
        return ["verilator"] if have_verilator else []
    # Keep `auto`/`both` unchanged: the normal phase-2 run is still the
    # Xcelium/Icarus pair.  Verilator is an explicit host oracle only.
    return [name for name, available in (("xrun", have_xrun), ("iverilog", have_iv))
            if available]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sim", choices=["auto", "xrun", "iverilog", "verilator", "both"],
                    default="auto")
    ap.add_argument("--backend", choices=["run2", "e0", "e1", "ecanon"], default="run2",
                    help="Lean semantics backend (run2, E-core-0, E-core-1, or canonical E)")
    ap.add_argument("--case", action="append", default=None,
                    help="restrict to one or more case names (repeat the option)")
    ap.add_argument("--cases", default=None, metavar="PATH",
                    help="the case file (default: harness/sv/cases2.json); "
                    "harness/sv/schedule_battery.json holds the canonical-E schedule battery")
    ap.add_argument("--workdir", default=None)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--xcheck", action=argparse.BooleanOptionalAction, default=True,
                    help="multi-point cross-check of every row with parameter "
                    "overrides (default: on)")
    ap.add_argument("--golden", nargs="?", const="", default=None,
                    metavar="PATH", help="also compare each simulated row with its pinned "
                    "Xcelium trace (bare option checks the exact-version pins; PATH selects one file; default: off)")
    ap.add_argument("--golden-strict", action="store_true",
                    help="with --golden: XREF-DIFF rows make the exit code nonzero")
    args = ap.parse_args()
    global CASES_JSON
    if args.cases is not None:
        CASES_JSON = os.path.abspath(args.cases)

    with open(CASES_JSON) as f:
        spec = json.load(f)
    cases = spec["cases"]
    if args.case is not None:
        wanted = set(args.case)
        cases = [c for c in cases if c["name"] in wanted]
        if not cases:
            print("no case named %s" % ", ".join("'%s'" % c for c in args.case))
            return 2

    # OPS-148 shape (d): this printed "all 0 case(s) passed" and exited 0.
    if not cases:
        print("diff_test2: COULD NOT VERIFY -- the case file has NO cases (%s)"
              % CASES_JSON)
        print("Nothing was compared, so this is not a pass.")
        return 1

    xref = None
    if args.golden is not None:
        try:
            xref = (xcelium_golden.VersionedXref() if args.golden == ""
                    else xcelium_golden.Xref(args.golden))
        except (OSError, ValueError) as exc:
            print("diff_test2: --golden: %s" % exc)
            return 2

    sims = requested_simulators(args.sim)
    if not sims and xref is None:
        if args.sim in ("xrun", "iverilog", "verilator"):
            print("diff_test2: requested simulator %s is unavailable (%s)" %
                  (args.sim, simulator_command("iverilog") if args.sim == "iverilog"
                   else args.sim))
            return 2
        print("SKIP: no requested simulator on PATH (sv phase-2 differential "
              "harness not exercised)")
        return 0

    try:
        report_simulator_versions(sims)
    except HarnessError as exc:
        print("diff_test2: %s" % exc)
        return 2

    ensure_oleans(args.verbose, args.backend)

    base = args.workdir or tempfile.mkdtemp(prefix="sv2diff_")
    failures = 0
    verified = 0
    skipped = 0
    disagreements = 0
    unavailable_backends = 0
    refusals = 0
    match_rows = 0
    detector_rows = 0
    race_rows = 0
    race_open = 0
    xchecked = 0
    xunconfirmed = 0
    xunavailable = 0
    retained_envelopes = prepare_retained_loops(cases, base, args.verbose)
    probes = prepare_probes(cases, base, args.verbose) if args.xcheck else {}
    for case in cases:
        name = case["name"]
        example = case["example"]
        top = case["top"]
        # Source file base name; defaults to the top module's name (the
        # register_file lives in cv32e40p_register_file_ff.sv but declares
        # module cv32e40p_register_file).
        fbase = case.get("file", top)
        try:
            dut_sv, default_envelope = resolve_case_files(example, fbase, top)
            envelope = retained_envelopes.get(name, default_envelope)
            # An input with both edge polarities needs a row-declared start
            # level (`start_levels`); without one the protocol is undefined.
            # The error is raised when a testbench is generated, so a refusal
            # row that compares no simulator trace is unaffected.
            try:
                case["_edge_inputs"] = gen_tb2.edge_inputs_from_envelope(
                    envelope, case.get("start_levels"))
            except gen_tb2.TbError as exc:
                case["_edge_inputs"] = []
                case["_edge_inputs_error"] = str(exc)
        except (HarnessError, OSError, ValueError) as exc:
            failures += 1
            print("%-24s ERROR: %s" % (name, exc))
            report_annotation("%s: %s" % (name, exc), level="error",
                              title="SV differential failure")
            continue
        # The testbench protocol is driven by the parser-retained event list,
        # including asynchronous reset inputs.  Keep this metadata attached to
        # the row so every simulator invocation uses the same AST-derived set.
        sigmas = case.get("accept_sigmas", ["src"])
        case_sims = [s for s in sims
                     if not (case.get("xrun_only") and s == "iverilog")
                     and not (case.get("iverilog_only") and s == "xrun")]
        if case.get("verilator_only"):
            case_sims = [s for s in case_sims if s == "verilator"]
        if not case_sims and xref is None:
            skipped += 1
            print("%-24s SKIP (required simulator not selected or unavailable)" % name)
            continue
        # The multi-point cross-check of this row (round 3 CX).
        xprobe = None
        xstatus = None
        if (args.xcheck and case.get("xcheck", True)
                and not case.get("memory") and case_point(case) is not None):
            st, info = probes.get(envelope, ("error", "no probe extraction"))
            if st == "ok":
                xprobe = info
            else:
                xstatus = (st, info)
        xout = []
        if args.backend == "e1":
            if case.get("memory"):
                skipped += 1
                print("%-24s SKIP (memory rows are outside E-core-1)" % name)
                continue
            runner = RUNNER_E1
        elif args.backend == "e0":
            if case.get("memory"):
                skipped += 1
                print("%-24s SKIP (memory rows are outside E-core-0)" % name)
                continue
            runner = RUNNER_E0
        elif args.backend == "ecanon":
            runner = RUNNER_ECANON
        else:
            # A small set of rows was admitted by canonical E before the
            # retiring run2 route grew a source-shaped process refusal.  Keep
            # that choice explicit per row so ordinary run2 refusal rows do
            # not silently change meaning.
            if case.get("canonical_e_default"):
                runner = RUNNER_ECANON
            else:
                runner = RUNNER_MEM if case.get("memory") else RUNNER
        # Some rows are refusals on the retiring run2 route but are admitted
        # by canonical E (for example the negedge receipt).  Such a row opts
        # into the canonical backend explicitly and is then compared as a
        # normal simulator trace.
        # A canonical-E row can opt into a refusal as well as an admitted
        # canonical-E execution.  The ordinary `canonical_e` marker keeps
        # existing run2-refusal rows on their trace path, while the explicit
        # `canonical_e_refusal` marker makes a containment check the selected
        # runner's loud error.  Issue-13 obligation rows are also executable
        # on canonical E and must report their named obligation.
        canonical_execution = runner == RUNNER_ECANON
        is_refusal = "refusal" in case and not (
            canonical_execution and
            (case.get("canonical_e") or case.get("canonical_e_default")
             or case.get("ecanon_obligation"))
            and not case.get("canonical_e_refusal"))
        if is_refusal:
            ok, detail = check_refusal(case, envelope, sigmas[0], xprobe, xout, runner)
            xnote = ""
            if xprobe is not None:
                bad = [ln for ln in xout if not ln.startswith("XCHECK ok")]
                xnote = "; xcheck: %s" % ("agree" if xout and not bad else
                                          "not agree (a loud row: informational): "
                                          + " | ".join(ln[:200] for ln in bad or ["no XCHECK line"]))
            elif xstatus is not None:
                xnote = "; xcheck %s" % xstatus[0]
            if ok:
                refusals += 1
                print("%-24s REFUSED (loud: %s; not a match%s)" % (name, detail, xnote))
            else:
                failures += 1
                print("%-24s FAIL: %s" % (name, detail))
                report_annotation("%s: %s" % (name, detail), level="error",
                                  title="SV differential failure")
            continue
        if xstatus is not None:
            if xstatus[0] == "unavailable":
                xunavailable += 1
                print("%-24s XCHECK-UNAVAILABLE: %s (cross-check not run)" % (name, xstatus[1]))
            else:
                failures += 1
                print("%-24s XCHECK-%s: %s" % (name, xstatus[0].upper(), xstatus[1]))
                report_annotation("%s: cross-check %s: %s" % (name, xstatus[0], xstatus[1]),
                                  level="error", title="SV differential failure")
                continue
        try:
            lean = {}
            ports = None
            obligations = []
            kernel_edges = []
            for i, sg in enumerate(sigmas):
                ports, lines = run_lean(envelope, name, sg,
                                        xprobe if i == 0 else None, xout, runner,
                                        obligations if i == 0 else None,
                                        kernel_edges if i == 0 else None)
                lean[sg] = lines
            if canonical_execution:
                # One protocol: the testbench uses the kernel's edge-input list
                # (names, start levels, preamble order), not a second walk of the
                # envelope (issue 13 round 3, audit finding 5).
                case["_edge_inputs"] = kernel_edges
                case.pop("_edge_inputs_error", None)
            want = case.get("ecanon_obligation") if canonical_execution else None
            if want and not any(ln.split()[1:2] == [want] for ln in obligations):
                raise HarnessError("expected canonical-E schedule obligation %s, got %s"
                                   % (want, obligations or "none"))
            race = case.get("schedule_race")
            if race is not None:
                check_race_row(case, race, args.backend, obligations, lean[sigmas[0]])
            # The cross-check verdict: `FAIL` lines (a silent difference, a
            # refusal, slang's metadata or errors at the point) fail the
            # case outright; `UNCONFIRMED` lines (the designs are equal
            # except where one side refuses) fail it unless the simulators
            # then verify the model at this very point (decided below).
            xunconf = []
            if xprobe is not None:
                xfail = [ln for ln in xout if not ln.startswith(("XCHECK ok", "XCHECK UNCONFIRMED"))]
                xunconf = [ln for ln in xout if ln.startswith("XCHECK UNCONFIRMED")]
                if not xout or xfail:
                    failures += 1
                    # The verdict line says what failed: only a `differ`
                    # verdict is a default-point fold.
                    print("%-24s XCHECK-FAIL: the multi-point cross-check does not agree at this point" % name)
                    for ln in xfail or ["(no XCHECK line)"]:
                        print("  " + ln)
                    report_annotation("%s: XCHECK-FAIL\n%s" % (name, "\n".join(xfail)),
                                      level="error", title="SV differential failure")
                    continue
            results = []
            ok = True
            declared_case = False
            compared = False
            unavailable_case = False
            for sim in case_sims:
                wd = os.path.join(base, name, sim)
                tb = (gen_tb2.generate_multi_tb2(top, ports, case)
                      if case.get("instants") is not None
                      else gen_tb2.generate_tb2(top, ports, case))
                try:
                    # File-backed elaboration tasks such as `$readmemh` resolve
                    # relative to the DUT's source directory in simulators.
                    # Keep that source-shaped lookup when the generated TB is
                    # run in its temporary work directory.
                    os.makedirs(wd, exist_ok=True)
                    source_dir = os.path.dirname(dut_sv)
                    for sidecar in os.listdir(source_dir):
                        if sidecar.lower().endswith((".hex", ".mem")):
                            shutil.copyfile(os.path.join(source_dir, sidecar),
                                            os.path.join(wd, sidecar))
                    runner = {"xrun": run_xcelium,
                              "iverilog": run_iverilog,
                              "verilator": run_verilator}[sim]
                    sim_lines = runner(dut_sv, tb, wd)
                except SimulatorError as error:
                    with open(dut_sv, "rb") as handle:
                        source_bytes = handle.read()
                    with open(envelope, "rb") as handle:
                        envelope_bytes = handle.read()
                    if sim == "iverilog":
                        unavailable = oracle_unavailability(
                            case, source_bytes, envelope_bytes, tb, dut_sv, error)
                    elif sim == "xrun":
                        unavailable = xcelium_unavailability(
                            case, source_bytes, envelope_bytes, tb, dut_sv, error)
                    else:
                        # Verilator is a requested, explicit host oracle. A
                        # failure is a real harness failure, never an oracle
                        # unavailability declaration silently attached to it.
                        raise
                    if unavailable is None:
                        raise
                    unavailable_case = True
                    unavailable_backends += 1
                    results.append("%s:UNAVAILABLE (%s)" % (sim, unavailable))
                    print("%-24s UNAVAILABLE ORACLE: %s (not verified)" %
                          (name, unavailable))
                    print(error)
                    report_annotation("%s: unavailable %s oracle %s; not verified" %
                                      (name, sim, unavailable))
                    continue
                if sim == "iverilog" and "icarus_unavailable" in case:
                    raise HarnessError("%s: Icarus restriction resolved; retire the declaration" % name)
                if sim == "xrun" and "xcelium_unavailable" in case:
                    raise HarnessError("%s: Xcelium restriction resolved; retire the declaration" % name)
                declared = None
                if "oracle_disagreement" in case:
                    with open(dut_sv, "rb") as handle:
                        source_bytes = handle.read()
                    with open(envelope, "rb") as handle:
                        envelope_bytes = handle.read()
                    declared = oracle_disagreement(
                        case, sim, source_bytes, envelope_bytes, tb, sim_lines, lean)
                if declared:
                    declared_case = True
                    results.append("%s:DECLARED DISAGREEMENT (%s)" % (sim, declared))
                    print("%-24s DECLARED SIMULATOR DISAGREEMENT: %s (not a match)"
                          % (name, declared))
                    print("  Reference: %s" % case["oracle_disagreement"]["reference"])
                    for label, trace in (("sim", sim_lines), ("lean", lean[sigmas[0]])):
                        for line in trace:
                            print("  %s: %s" % (label, line))
                    report_annotation("%s: declared simulator disagreement %s; not a match" % (name, declared))
                    continue
                compared = True
                matched = None
                for sg in sigmas:
                    if sim_lines == lean[sg]:
                        matched = sg
                        break
                if matched is None and race is not None:
                    # A race row: the standard leaves this order open, and the
                    # row's pinned obligation says so; a simulator taking the
                    # other order is recorded, never counted as a match.
                    race_open += 1
                    results.append("%s:OTHER ORDER" % sim)
                    print("%-24s OPEN RACE vs %s: the simulator takes another order the "
                          "standard allows (obligation open, not a match)" % (name, sim))
                    print(diff_traces(sim_lines, lean[sigmas[0]]))
                elif matched is None:
                    ok = False
                    results.append("%s:MISMATCH" % sim)
                    print("%-24s FAIL vs %s" % (name, sim))
                    difference = diff_traces(sim_lines, lean[sigmas[0]])
                    print(difference)
                    report_annotation("%s: mismatch vs %s\n%s" % (name, sim, difference),
                                      level="error", title="SV differential failure")
                else:
                    results.append("%s:ok(%s)" % (sim, matched))
            if ok and xunconf and (declared_case or unavailable_case or not compared):
                # Nothing but a simulator at this point could vouch for the
                # envelope where the point extraction refuses: unverified.
                ok = False
                print("%-24s XCHECK-FAIL: cross-check UNCONFIRMED and no simulator verified the point" % name)
                for ln in xunconf:
                    print("  " + ln)
            xdecl = case.get("oracle_disagreement") or {}
            if ok and xdecl.get("sim") == "xcelium" and not declared_case:
                # An Xcelium departure is declared on this row but no live xrun
                # compared it: the Icarus match above is not the whole story.
                results.append("xcelium:DECLARED DEPARTURE (%s; checked by --golden, not here)"
                               % xdecl.get("id"))
            if ok:
                if xprobe is not None:
                    if xunconf:
                        xunconfirmed += 1
                        results.append("xcheck:UNCONFIRMED, simulator-verified")
                        for ln in xunconf:
                            print("  " + ln)
                    else:
                        xchecked += 1
                        results.append("xcheck:agree")
                # Canonical E: "verified" needs a discharged schedule
                # status, and no status can be discharged today, so a
                # matching row is never verified: it is a MATCH of the
                # executor's order.  Rows of a design on which a schedule
                # obligation are counted separately as well.
                ecanon_match = canonical_execution and compared and not declared_case
                if declared_case:
                    disagreements += 1
                elif race is not None:
                    race_rows += 1
                elif ecanon_match:
                    match_rows += 1
                    if obligations:
                        detector_rows += 1
                elif compared:
                    verified += 1
                else:
                    skipped += 1
                if not compared and not declared_case:
                    verdict = "SKIP"
                elif declared_case or unavailable_case:
                    verdict = "CHECKED"
                elif race is not None:
                    verdict = "RACE ROW (open obligations pinned: %s; executor trace pinned; not a match)" % (
                        "; ".join("%s %s" % (k, s) for k, s in race["obligations"]))
                elif ecanon_match:
                    verdict = "MATCH (executor order; schedule not established%s)" % (
                        "; obligations: " + "; ".join(ln[len("OBLIGATION "):] for ln in obligations)
                        if obligations else "; no obligation")
                else:
                    verdict = "PASS"
                print("%-24s %s  [%s]  (%d cycles)"
                      % (name, verdict, ", ".join(results), len(lean[sigmas[0]])))
            else:
                failures += 1
            if xref is not None:
                tb_golden = (gen_tb2.generate_multi_tb2(top, ports, case)
                             if case.get("instants") is not None
                             else gen_tb2.generate_tb2(top, ports, case))
                declaration = None
                if (case.get("oracle_disagreement") or {}).get("sim") == "xcelium":
                    declaration = xcelium_declaration(case, dut_sv, envelope, tb_golden, lean)
                status, detail = xref.check(
                    name, dut_sv, tb_golden,
                    case.get("params"), [lean[sg] for sg in sigmas], diff_traces, declaration)
                print("%-24s %s" % (name, status))
                for ln in detail:
                    print("  " + ln)
        except (HarnessError, gen_tb2.TbError) as exc:
            failures += 1
            print("%-24s ERROR: %s" % (name, exc))
            report_annotation("%s: %s" % (name, exc), level="error",
                              title="SV differential failure")
    if not args.keep and args.workdir is None:
        shutil.rmtree(base, ignore_errors=True)
    if xref is not None:
        print(xref.summary())
    if failures:
        print("%d case(s) failed" % failures)
        return 1
    print("%d case(s) verified, %d skipped, %d declared simulator disagreement(s), %d unavailable backend(s), %d loud refusal(s), %d MATCH row(s) of the executor order (schedule not established), %d of them with an obligation"
          % (verified, skipped, disagreements, unavailable_backends, refusals, match_rows, detector_rows))
    if race_rows:
        print("%d race row(s) (open schedule obligations pinned; not matches), %d simulator run(s) "
              "taking another order the standard allows" % (race_rows, race_open))
    if args.xcheck:
        print("multi-point cross-check: %d row point(s) agree, %d unconfirmed but "
              "simulator-verified, %d unavailable (sources off-machine)"
              % (xchecked, xunconfirmed, xunavailable))
    if xref is not None and args.golden_strict and xref.counts["diff"]:
        print("--golden-strict: %d XREF-DIFF row(s)" % xref.counts["diff"])
        return 1
    return 0 if (verified or disagreements or refusals or match_rows or race_rows
                 or (xref is not None and xref.counts["match"] + xref.counts["declared"]
                     + xref.counts["diff"])) else 1


if __name__ == "__main__":
    sys.exit(main())
