#!/usr/bin/env python3
"""SV M0 differential harness: Lean cycle semantics vs a reference simulator.

Backends (--sim): Xcelium `xrun` (normative for M0, present on the lab host)
and Icarus Verilog `iverilog`/`vvp` (portable, used on generic CI; 4-state,
so x/z cases are in scope). Default `auto` prefers xrun, then iverilog.
No available simulator means COULD NOT VERIFY, exit 1. Unexpected
mismatches are hard failures. A documented Icarus disagreement requires
the exact bound source, envelope, stimulus, generated testbench and BOTH
complete traces; it is reported separately from simulator matches.

Per case in harness/sv/cases.json:
  1. generate a testbench (gen_tb.py) from the case + the example's extractor
     envelope (Examples/system-verilog/<name>/<name>.sv.json), run it under the selected
     simulator in a /tmp work dir, and collect the canonical
     `CYCLE <k> <name>=<binary>...` lines (negedge-sampled);
  2. run the Lean interpreter on the same envelope + case via
     `lake env lean --run harness/sv/runner.lean` and collect its lines;
  3. diff line-by-line. A case passes iff the simulator trace equals the Lean
     trace for some schedule in the case's `accept_sigmas` (default: just
     `src`, source order; `race_blk` legitimately accepts `src` or `rev` and
     the table reports which one matched).

The IEEE arithmetic rule and recorded Xcelium observation adjudicate the
Icarus unary-plus discrepancy; see docs/sv-unary-arithmetic.md. A changed
or resolved disagreement fails until reviewed, rather than becoming a skip.

Usage: python3 harness/sv/diff_test.py [--sim {auto,xrun,iverilog}]
                                       [--case NAME] [--workdir DIR] [--keep]
Exit status: 0 iff every selected case matched or reproduced an exact
documented simulator disagreement, with separate counts for each outcome.

Prerequisite plumbing: the runner imports LeanModels.Sv.*, whose modules are
not all reached by the ordinary library roots. This script asks Lake to build
the complete runner import set so transitive guards such as ClockGuard0 and
PreemptGuard2 are emitted before the runner starts.
"""

import argparse
import atexit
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
CASES_JSON = os.path.join(HARNESS_DIR, "cases.json")
RUNNER = os.path.join("harness", "sv", "runner.lean")  # repo-relative for lake

sys.path.insert(0, HARNESS_DIR)
import gen_tb  # noqa: E402
from oracle_disagreements import HarnessError, oracle_disagreement, report_annotation  # noqa: E402

# Lake resolves the transitive dependency order. Keep every direct runner
# import here, including guards that are not pulled in by Json or Semantics.
SV_LEAN_TARGETS = [
    "LeanModels.Sv.Basic",
    "LeanModels.Sv.Ast",
    "LeanModels.Sv.Json",
    "LeanModels.Sv.Semantics",
    "LeanModels.Sv.ClockGuard0",
    "LeanModels.Sv.PreemptGuard2",
]

SIGMA_NAMES = ("src", "rev")


def run_cmd(cmd, cwd, timeout):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, universal_newlines=True,
                       timeout=timeout)
    return p


def ensure_oleans(verbose):
    """Build every direct and transitive module imported by the runner."""
    if verbose:
        print("  [olean] checking runner dependencies with Lake")
    p = run_cmd(["lake", "build", *SV_LEAN_TARGETS], cwd=REPO, timeout=900)
    if p.returncode != 0:
        raise HarnessError("lake build failed for SV runner dependencies:\n%s\n%s"
                           % (p.stdout[-2000:], p.stderr[-2000:]))


# Keep one M0 Lean interpreter alive for ordinary rows. Starting `lake env
# lean --run` for every case repeats the same import and elaboration startup,
# which made the complete M0 phase exceed its CI wall on a cold runner. The
# runner server preserves the existing per-row output and error contract.
_LEAN_SERVERS = {}


class _RunnerServerError(HarnessError):
    """A server row failed while preserving its emitted diagnostic lines."""

    def __init__(self, status, lines):
        self.output = "\n".join(lines)
        super().__init__("lean runner failed (%d):\n%s" %
                         (status, self.output[-2000:]))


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


def _run_lean_server(envelope_rel, case_name, sigma):
    proc = _LEAN_SERVERS.get(RUNNER)
    if proc is None or proc.poll() is not None:
        proc = subprocess.Popen(
            ["lake", "env", "lean", "--run", RUNNER, "--server"],
            cwd=REPO, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, bufsize=1)
        _LEAN_SERVERS[RUNNER] = proc
    fields = [os.path.abspath(os.path.join(REPO, envelope_rel)),
              os.path.abspath(CASES_JSON), case_name, sigma]
    try:
        proc.stdin.write("\t".join(fields) + "\n")
        proc.stdin.flush()
    except (BrokenPipeError, OSError) as exc:
        _LEAN_SERVERS.pop(RUNNER, None)
        raise HarnessError("lean runner server stopped before request: %s" % exc)
    lines = []
    deadline = time.monotonic() + 900
    status = None
    while status is None:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            proc.terminate()
            _LEAN_SERVERS.pop(RUNNER, None)
            raise HarnessError("lean runner server timed out")
        ready, _, _ = select.select([proc.stdout], [], [], remaining)
        if not ready:
            proc.terminate()
            _LEAN_SERVERS.pop(RUNNER, None)
            raise HarnessError("lean runner server timed out")
        line = proc.stdout.readline()
        if line == "":
            _LEAN_SERVERS.pop(RUNNER, None)
            raise HarnessError("lean runner server exited before status marker")
        line = line.rstrip("\n")
        if line.startswith("SVBATCH-RECORD "):
            try:
                _, rest = line.split(" ", 1)
                rc_text, payload = rest.split("\t", 1)
                status = int(rc_text)
            except ValueError:
                raise HarnessError("lean runner server emitted malformed record: %s" % line)
            lines.extend(payload.split("\x1f") if payload else [])
        else:
            lines.append(line)
    if status != 0:
        raise _RunnerServerError(status, lines)
    return lines


def cycle_lines(text):
    return [ln.rstrip() for ln in text.splitlines() if ln.startswith("CYCLE ")]


def run_xcelium(example_sv, tb_text, workdir):
    os.makedirs(workdir, exist_ok=True)
    tb_path = os.path.join(workdir, "tb.sv")
    with open(tb_path, "w") as f:
        f.write(tb_text)
    cmd = ["xrun", "-sv", "-q", "-timescale", "1ns/1ns", example_sv, tb_path]
    p = run_cmd(cmd, cwd=workdir, timeout=600)
    if p.returncode != 0:
        raise HarnessError("xrun failed (%d) in %s:\n%s\n%s"
                           % (p.returncode, workdir, p.stdout[-3000:], p.stderr[-2000:]))
    return cycle_lines(p.stdout)


def run_iverilog(example_sv, tb_text, workdir):
    os.makedirs(workdir, exist_ok=True)
    tb_path = os.path.join(workdir, "tb.sv")
    with open(tb_path, "w") as f:
        f.write(tb_text)
    sim_path = os.path.join(workdir, "sim")
    p = run_cmd(["iverilog", "-g2012", "-o", sim_path, tb_path, example_sv],
                cwd=workdir, timeout=300)
    if p.returncode != 0:
        raise HarnessError("iverilog failed (%d) in %s:\n%s\n%s"
                           % (p.returncode, workdir, p.stdout[-3000:], p.stderr[-2000:]))
    p = run_cmd(["vvp", sim_path], cwd=workdir, timeout=600)
    if p.returncode != 0:
        raise HarnessError("vvp failed (%d) in %s:\n%s\n%s"
                           % (p.returncode, workdir, p.stdout[-3000:], p.stderr[-2000:]))
    return cycle_lines(p.stdout)


# name -> (runner, tools that must be on PATH)
SIMULATORS = {
    "xrun": (run_xcelium, ("xrun",)),
    "iverilog": (run_iverilog, ("iverilog", "vvp")),
}


def sim_available(name):
    return all(shutil.which(t) for t in SIMULATORS[name][1])


def resolve_sim(requested):
    """Return the simulator name to use, or None for a --sim auto SKIP."""
    if requested != "auto":
        if not sim_available(requested):
            missing = [t for t in SIMULATORS[requested][1] if not shutil.which(t)]
            raise HarnessError("--sim %s requested but not on PATH (missing: %s)"
                               % (requested, ", ".join(missing)))
        return requested
    for name in ("xrun", "iverilog"):  # xrun (normative) preferred
        if sim_available(name):
            return name
    return None


def run_lean(envelope_rel, case_name, sigma):
    return cycle_lines("\n".join(_run_lean_server(envelope_rel, case_name, sigma)))


def run_lean_refusal(envelope_rel, case_name, sigma, kind):
    """The M0 refusal rows are differential rows too: no simulator is run,
    and the runner must fail loudly with the recorded kind."""
    try:
        text = "\n".join(_run_lean_server(envelope_rel, case_name, sigma))
    except _RunnerServerError as error:
        text = error.output
    if not text.startswith("ERROR:") and "ERROR:" not in text:
        raise HarnessError("refusal row %s [%s] unexpectedly ran" %
                           (case_name, sigma))
    if kind not in text:
        raise HarnessError("refusal row %s [%s] named no %s:\n%s" %
                           (case_name, sigma, kind, text[-3000:]))
    return text


def show_diff(sim, case_name, sigma, sim_lines, lean):
    print("  MISMATCH for case '%s' (sigma=%s): %s vs Lean:"
          % (case_name, sigma, sim))
    n = max(len(sim_lines), len(lean))
    for i in range(n):
        x = sim_lines[i] if i < len(sim_lines) else "<missing>"
        l = lean[i] if i < len(lean) else "<missing>"
        marker = " " if x == l else "!"
        print("  %s %8s: %s" % (marker, sim, x))
        if x != l:
            print("  %s     lean: %s" % (marker, l))


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--sim", choices=["auto", "xrun", "iverilog"], default="auto",
                    help="simulator backend (auto: xrun if on PATH, else "
                         "iverilog; if none, COULD NOT VERIFY with exit 1)")
    ap.add_argument("--case", help="run only the named case")
    ap.add_argument("--workdir", help="simulator work dir (default: mkdtemp under /tmp)")
    ap.add_argument("--keep", action="store_true", help="keep the work dir")
    args = ap.parse_args()

    # CASES FIRST, SIMULATOR SECOND. The skip below has to say how many cases
    # it did NOT verify, and it cannot count them before they are loaded.
    with open(CASES_JSON) as f:
        cases_doc = json.load(f)
    cases = cases_doc["cases"]
    if args.case:
        cases = [c for c in cases if c["name"] == args.case]
        if not cases:
            print("no case named '%s'" % args.case)
            return 2

    # AN EMPTY CASE FILE IS A BROKEN HARNESS, NEVER A CLEAN RUN. This printed
    # `overall: PASS` and exited 0 with an empty table -- a verdict about
    # nothing (OPS-148 shape (d)).
    if not cases:
        print("diff_test: COULD NOT VERIFY -- the case file has NO cases (%s)"
              % CASES_JSON)
        print("Nothing was compared, so this is not a pass.")
        return 1

    # THREE STATES, not two. A run that verified nothing must not exit 0.
    sim = resolve_sim(args.sim)
    if sim is None:
        # A refusal-only selection is fully verifiable without a simulator:
        # the M0 runner itself is the loud oracle for the recorded boundary.
        if all("refusal" in c for c in cases):
            ensure_oleans(verbose=True)
            for case in cases:
                example = case["example"]
                envelope_rel = os.path.join(
                    "Examples", "system-verilog", example, example + ".sv.json")
                for sigma in case.get("accept_sigmas", ["src"]):
                    run_lean_refusal(envelope_rel, case["name"], sigma,
                                     case["refusal"])
            print("diff_test: OK -- %d loud-refusal row(s) verified without a simulator" % len(cases))
            return 0
        if args.sim != "auto":
            print("diff_test: FAIL -- simulator %r was requested and is not on "
                  "PATH (needs %s)"
                  % (args.sim, " + ".join(SIMULATORS[args.sim][1])))
            print("An explicit request that cannot be honoured is an "
                  "environment error, not a result.")
            return 1
        print("diff_test: COULD NOT VERIFY -- no simulator on PATH (want xrun "
              "or iverilog+vvp): 0 of %d cases verified" % len(cases))
        print("Nothing was compared. This is NOT evidence that the model "
              "agrees with a simulator.")
        return 1
    run_sim = SIMULATORS[sim][0]
    print("simulator: %s" % sim)

    workroot = args.workdir or tempfile.mkdtemp(prefix="sv-diff-", dir="/tmp")
    made_tmp = args.workdir is None
    print("workdir: %s" % workroot)

    print("ensuring LeanModels.Sv oleans are fresh ...")
    ensure_oleans(verbose=True)

    results = []
    all_pass = True
    for case in cases:
        name = case["name"]
        example = case["example"]
        sigmas = case.get("accept_sigmas", ["src"])
        for s in sigmas:
            if s not in SIGMA_NAMES:
                raise HarnessError("case %s: unknown sigma '%s'" % (name, s))
        envelope_rel = os.path.join(
            "Examples", "system-verilog", example, example + ".sv.json")
        example_sv = os.path.join(
            REPO, "Examples", "system-verilog", example, example + ".sv")
        with open(os.path.join(REPO, envelope_rel), "rb") as f:
            envelope_bytes = f.read()
        envelope = json.loads(envelope_bytes)
        with open(example_sv, "rb") as f:
            source_bytes = f.read()

        if "refusal" in case:
            for sigma in sigmas:
                run_lean_refusal(envelope_rel, name, sigma, case["refusal"])
            print("  REFUSE: %s (%s)" % (name, case["refusal"]))
            results.append((name, example, len(case["stimulus"]), sigmas,
                            "refusal", None))
            continue

        print("case %-20s (%s, %d cycles) ..." % (name, example, len(case["stimulus"])))
        tb_text = gen_tb.generate_tb(envelope, case)
        sim_trace = run_sim(example_sv, tb_text, os.path.join(workroot, name))
        if len(sim_trace) != len(case["stimulus"]):
            raise HarnessError("case %s: %s produced %d CYCLE lines for %d cycles"
                               % (name, sim, len(sim_trace), len(case["stimulus"])))

        matched = None
        lean_by_sigma = {}
        for sigma in sigmas:
            lean = run_lean(envelope_rel, name, sigma)
            lean_by_sigma[sigma] = lean
            if lean == sim_trace:
                matched = sigma
                break
        declared = None
        try:
            declared = oracle_disagreement(
                case, sim, source_bytes, envelope_bytes, tb_text,
                sim_trace, lean_by_sigma)
        except HarnessError as error:
            print("  FAIL: %s" % error)
            matched = None
        if matched == "refusal":
            sig = "refusal"
            res = "REFUSE"
        elif declared:
            print("  DECLARED SIMULATOR DISAGREEMENT: %s (not a match)" % declared)
            print("  Reference: %s" % case["oracle_disagreement"]["reference"])
            report_annotation("%s: declared simulator disagreement %s; not a match" % (name, declared))
        if matched is None:
            if declared is None:
                all_pass = False
            for sigma, lean in lean_by_sigma.items():
                show_diff(sim, name, sigma, sim_trace, lean)
        results.append((name, example, len(case["stimulus"]), sigmas, matched, declared))

    print()
    print("simulator: %s" % sim)
    print("%-22s %-10s %7s  %-18s %s" % ("CASE", "EXAMPLE", "CYCLES", "SIGMA", "RESULT"))
    print("-" * 72)
    for name, example, ncyc, sigmas, matched, declared in results:
        if declared:
            sig = "/".join(sigmas)
            res = "DECLARED DISAGREEMENT (%s)" % declared
        elif matched is None:
            sig = "/".join(sigmas)
            res = "FAIL"
        else:
            sig = "sigma_" + matched
            res = "PASS" if sigmas == ["src"] else "PASS (matched %s)" % ("sigma_" + matched)
        print("%-22s %-10s %7d  %-18s %s" % (name, example, ncyc, sig, res))
    print("-" * 72)
    matches = sum(matched is not None for _, _, _, _, matched, _ in results)
    disagreements = sum(declared is not None for _, _, _, _, _, declared in results)
    print("overall: %s (%d matched, %d declared simulator disagreement(s), %d failed)"
          % ("OK" if all_pass else "FAIL", matches, disagreements,
             len(results) - matches - disagreements))

    if made_tmp and not args.keep and all_pass:
        shutil.rmtree(workroot, ignore_errors=True)
    return 0 if all_pass else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except HarnessError as e:
        print("HARNESS ERROR: %s" % e)
        sys.exit(3)
