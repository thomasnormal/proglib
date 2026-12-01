#!/usr/bin/env python3
"""ci_known_red.py -- one verdict per CI phase, against ONE known-red file.

    python3 tools/ci_known_red.py record --results DIR --phase NAME --rc N
                                         --log FILE [--seconds S] [--scope FILE]
    python3 tools/ci_known_red.py check  --results DIR [--phase NAME ...]
                                         [--summary FILE] [--annotate]
    python3 tools/ci_known_red.py propose --results DIR
    python3 tools/ci_known_red.py validate
    python3 tools/ci_known_red.py --self-test

WHY.  Until 2026-12 CI ran every phase inside one step whose status had been
red since 2026-10-22, so a NEW red changed no status: it sat at the end of a
236 MB log beside the old ones.  This tool gives every phase its own verdict
and separates the reds everybody already knows about from the new ones.

THE KNOWN-RED FILE (tools/ci_known_red.tsv) is the only place a red may be
excused.  One row per red ITEM, tab-separated:

    phase  item  owner  since  first_bad  note

`item` is what the phase's own output names (a module path, a test, a
differential row, an envelope).  `owner` is the lane that owns the repair,
`since` the date the item went red and `first_bad` the first bad commit.
The file is enforced in BOTH directions:

  * a red item that is not in the file FAILS (a NEW red);
  * an entry whose item was measured and is now green FAILS too, until the
    entry is removed -- so the list can only shrink, and only deliberately.

An item that was not measured (the phase was not selected, was skipped, died
before reaching it, or the push did not touch it) is neither: it is reported
as NOT MEASURED and decides nothing.

`*` as the item excuses a failure whose items this tool cannot enumerate
(the phase's output names none); `*<=N` excuses up to N enumerated red items
of the phase without naming them, and FAILS when there are more.  Both exist
only for phases whose items could not yet be listed; prefer named items.

`record` is called by tools/ci.sh after each phase when it runs with
--results; it reads the phase log, extracts the red items with the phase's
parser, and writes DIR/<phase>.json.  `check` compares those results with the
file, prints the table (phase, result, count, first failing item) and, with
--summary, appends it as Markdown to that file ($GITHUB_STEP_SUMMARY in CI).
`propose` prints file rows for the current unexcused reds, for a deliberate
commit; it never writes the file.

Exit status of `check`: 0 when every red is known and no entry is stale,
1 otherwise, 2 on a usage or file error.  Python 3.9 compatible.
"""

import argparse
import datetime
import json
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KNOWN_FILE = os.path.join(ROOT, "tools", "ci_known_red.tsv")
PHASE_FILE = os.path.join(ROOT, "tools", "ci_phases.tsv")
OWNERS = ("python", "harness", "sv-semantics", "sv-loader", "c", "cpp",
          "spice", "rv", "infra")
FIELDS = ("phase", "item", "owner", "since", "first_bad", "note")
TAIL_LINES = 40


# --------------------------------------------------------------- parsers
#
# Each parser returns (items, complete, green):
#   items     the red items named by the phase's output (a list);
#   complete  True when the output says the phase measured EVERYTHING in its
#             scope, so an in-scope item it did not name is green;
#   green     items the output explicitly measured green (lake-build probes).
# A parser never decides pass or fail: the phase's exit status does.

TRACEBACK = "Traceback (most recent call last)"


def _module_to_path(mod):
    """`Examples.«system-verilog».always.proof` -> its source path."""
    parts = [p.strip("«»") for p in mod.split(".")]
    return "/".join(parts) + ".lean"


def parse_lake(text):
    items = []
    for m in re.finditer(r"^error: (?:\./)*([^\s:]+\.lean):\d+:\d+", text, re.M):
        items.append(m.group(1))
    for m in re.finditer(r"^\s*✖ \[\d+/\d+\] (?:Building|Compiling) (\S+)", text, re.M):
        items.append(_module_to_path(m.group(1)))
    block = re.search(r"^Some required (?:targets|builds) logged failures:\n((?:- .*\n?)+)",
                      text, re.M)
    if block:
        for line in block.group(1).splitlines():
            name = line[2:].strip()
            if name and ":" not in name and "/" not in name:
                items.append(_module_to_path(name))
    green = re.findall(r"^PROBE-GREEN (\S+)$", text, re.M)
    return _uniq(items), False, green


def parse_unittest(text):
    items = []
    for kind, test, where in re.findall(r"^(FAIL|ERROR): (\w+) \(([\w.]+)\)", text, re.M):
        parts = where.split(".")
        if parts and parts[-1] == test:      # the Python 3.11+ spelling
            parts = parts[:-1]
        items.append("%s.%s" % (parts[-1] if parts else "?", test))
    complete = bool(re.search(r"^Ran \d+ tests? in ", text, re.M))
    return _uniq(items), complete, []


def parse_diff_test(text):
    items = re.findall(r"^FAILED-ROW\t([^\t\n]+)\t", text, re.M)
    complete = bool(re.search(r"^\d+ cases: \d+ failed", text, re.M))
    return _uniq(items), complete, []


def parse_refusal_census(text):
    items = re.findall(r"^DRIFT: (?:whitelisted row |loud script )?(\S+)", text, re.M)
    items += re.findall(r"^(\S+)\s+\S+.*<<< DRIFT", text, re.M)
    complete = bool(re.search(r"^\d+ drifts?$", text, re.M))
    return _uniq(items), complete, []


def parse_survey(text):
    items = re.findall(r"^  (?:DIVERGE|HUNG|RUNNER)\s+(\S+)", text, re.M)
    complete = "DIVERGENCES:" in text
    return _uniq(items), complete, []


ENVELOPE_BAD = ("STALE", "EXTRACT-FAILED", "UNREADABLE", "SOURCES-MISSING",
                "DATA-MISSING", "NO-RECIPE", "UNSAFE-SOURCE")


def parse_envelope_fresh(text):
    items = re.findall(r"^(?:%s)\s+(\S+)" % "|".join(ENVELOPE_BAD), text, re.M)
    # the counts line `_report` prints last, not the frontend line printed first
    complete = bool(re.search(r"^envelope_fresh\[\w+\]: (?:[A-Z-]+ \d+(?:, )?)*$", text, re.M))
    return _uniq(items), complete, []


def parse_round_trip(text):
    items = [m.group(1) for m in
             re.finditer(r"^(?:DIVERGE|TIMEOUT|REFUSE)\s+(\S+)\s.*$", text, re.M)
             if "[not live]" not in m.group(0)]
    complete = bool(re.search(r"^sv_round_trip: (?:PASS|FAIL)", text, re.M))
    return _uniq(items), complete, []


def parse_sv2(text):
    # A case line is `<case> <verdict>`.  The multi-point cross-check also prints
    # its own detail lines, `XCHECK ok|FAIL|UNCONFIRMED <point> ...`, at column 0;
    # "XCHECK" is not a case (long run 46687396383 counted it as one).
    items = re.findall(r"^(?!XCHECK\s)(\S+)\s+(?:FAIL\b|ERROR:|XCHECK-(?!UNAVAILABLE)[A-Z]+\b)",
                       text, re.M)
    complete = bool(re.search(r"^\d+ case\(s\) (?:failed|verified)", text, re.M))
    return _uniq(items), complete, []


def parse_selftests(text):
    items = re.findall(r"SELF-TEST FAILED: (.+?) \(exit \d+\)", text)
    return _uniq(items), "SELF-TEST FAILED" in text, []


PARSERS = {
    "lake-build": parse_lake,
    "lean-smoke-build": parse_lake,
    "py-harness": parse_diff_test,
    "py-proof-interpreter": parse_diff_test,
    "py-refusal-census": parse_refusal_census,
    "leanpy-survey": parse_survey,
    "py-envelope-fresh": parse_envelope_fresh,
    "sv-envelope-fresh": parse_envelope_fresh,
    "sv-round-trip": parse_round_trip,
    "tool-self-tests": parse_selftests,
}


def parser_for(phase):
    if phase in PARSERS:
        return PARSERS[phase]
    if phase.startswith("sv2-"):
        return parse_sv2
    return parse_unittest


def _uniq(xs):
    seen, out = set(), []
    for x in xs:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


# --------------------------------------------------------------- files

def read_phases(path=PHASE_FILE):
    """phase -> (class, lane), from the one phase table."""
    table = {}
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) < 3:
                raise ValueError("%s:%d: want phase, class, lane" % (path, n))
            table[cols[0]] = (cols[1], cols[2])
    return table


def read_known(path=KNOWN_FILE, phases=None):
    """The known-red rows, validated.  Raises ValueError naming the line."""
    rows = []
    seen = set()
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) != len(FIELDS):
                raise ValueError("%s:%d: want %d tab-separated fields (%s), got %d"
                                 % (path, n, len(FIELDS), ", ".join(FIELDS), len(cols)))
            row = dict(zip(FIELDS, cols))
            if row["owner"] not in OWNERS:
                raise ValueError("%s:%d: owner %r is not one of %s"
                                 % (path, n, row["owner"], ", ".join(OWNERS)))
            try:
                datetime.date.fromisoformat(row["since"])
            except ValueError:
                raise ValueError("%s:%d: since %r is not YYYY-MM-DD" % (path, n, row["since"]))
            if not re.fullmatch(r"[0-9a-f]{7,40}", row["first_bad"]):
                raise ValueError("%s:%d: first_bad %r is not a commit hash"
                                 % (path, n, row["first_bad"]))
            if phases is not None and row["phase"] not in phases:
                raise ValueError("%s:%d: phase %r is not in tools/ci_phases.tsv"
                                 % (path, n, row["phase"]))
            if not row["item"]:
                raise ValueError("%s:%d: empty item" % (path, n))
            key = (row["phase"], row["item"])
            if key in seen:
                raise ValueError("%s:%d: duplicate entry %s %s" % (path, n, key[0], key[1]))
            seen.add(key)
            row["line"] = n
            rows.append(row)
    return rows


def registered_phases(path=os.path.join(ROOT, "tools", "ci.sh")):
    """The phase names tools/ci.sh registers: `step`/`maybe`/`maybe_lean`
    lines, literal names recorded into pass/fail/skip, the Spectre list and
    the simulator guard lists -- outside the --verify-guards fixture block,
    whose stubbed rows are not gates (the cut tools/laws.sh makes too)."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    start = text.find('if [ "$VERIFY_GUARDS" = "1" ]; then')
    stop = text.find("verify-guards: $vok ok", start)
    if start >= 0 and stop > start:
        text = text[:start] + text[stop:]
    names = set(re.findall(r'^\s*(?:step|maybe|maybe_lean)\s+"([^"$]+)"', text, re.M))
    for rec in re.findall(r'(?:pass|fail|skip)\+=\(([^)]*)\)', text):
        names.update(re.findall(r'"([a-z0-9][a-z0-9-]*)"', rec))
    for block in re.findall(r'^\s*spectre_steps=\(([^)]*)\)', text, re.M):
        names.update(re.findall(r'"([a-z0-9][a-z0-9-]*)"', block))
    for block in re.findall(r'^(?:SV|SPICE)_SIM_PHASES="([^"]*)"', text, re.M):
        names.update(block.split())
    names.update(re.findall(r'^\s*ci_record ([a-z0-9-]+) ', text, re.M))
    return names


SMOKE_FILE = os.path.join(ROOT, "tools", "sv_smoke_targets.txt")


def check_smoke(known, path=SMOKE_FILE):
    """The SV smoke set (tools/sv_smoke_targets.txt) must name existing SV
    Examples, and none of them may be a known red: the long job builds it first
    to learn within minutes that the toolchain and the core library still work."""
    if not os.path.exists(path):
        return []
    bad = []
    red = {r["item"] for r in known if r["phase"] in ("lake-build", "lean-smoke-build")}
    with open(path, encoding="utf-8") as f:
        targets = [ln.split("#")[0].strip() for ln in f]
    targets = [t for t in targets if t]
    if not targets:
        bad.append("tools/sv_smoke_targets.txt lists no target")
    for t in targets:
        if not (t.startswith("Examples/system-verilog/") and t.endswith(".lean")):
            bad.append("smoke target %s is not an Examples/system-verilog .lean file" % t)
        elif not os.path.isfile(os.path.join(ROOT, t)):
            bad.append("smoke target %s does not exist" % t)
        if t in red:
            bad.append("smoke target %s is a known red; the smoke set must be green" % t)
    return bad


def _bound(item):
    """`*<=N` -> N, `*` -> None (unbounded), otherwise -1 (a named item)."""
    if item == "*":
        return None
    m = re.fullmatch(r"\*<=(\d+)", item)
    return int(m.group(1)) if m else -1


# --------------------------------------------------------------- record

def record(results, phase, rc, log, seconds=None, scope_file=None):
    try:
        with open(log, encoding="utf-8", errors="replace") as f:
            text = f.read()
    except OSError:
        text = ""
    items, complete, green = parser_for(phase)(text)
    crash = TRACEBACK in text and not complete
    if rc == 0:
        items, complete = [], True
    scope = None
    if scope_file:
        with open(scope_file, encoding="utf-8") as f:
            listed = [ln.strip() for ln in f if ln.strip()]
        scope = None if listed == ["ALL"] else listed
    tail = text.splitlines()[-TAIL_LINES:]
    out = {"phase": phase, "rc": rc, "status": "pass" if rc == 0 else "fail",
           "seconds": seconds, "items": items, "complete": complete and not crash,
           "crash": crash, "green": green, "scope": scope,
           "log": os.path.basename(log), "tail": tail}
    os.makedirs(results, exist_ok=True)
    with open(os.path.join(results, phase + ".json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    return out


def record_skip(results, phase, reason):
    out = {"phase": phase, "rc": None, "status": "skip", "reason": reason,
           "items": [], "complete": False, "crash": False, "green": [], "scope": None}
    os.makedirs(results, exist_ok=True)
    with open(os.path.join(results, phase + ".json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    return out


def load_results(results, only=None):
    out = {}
    if not os.path.isdir(results):
        return out
    for name in sorted(os.listdir(results)):
        if not name.endswith(".json"):
            continue
        with open(os.path.join(results, name), encoding="utf-8") as f:
            r = json.load(f)
        if only and r["phase"] not in only:
            continue
        out[r["phase"]] = r
    return out


# --------------------------------------------------------------- judge

def judge(results, known):
    """Per phase: verdict, known reds, new reds, stale entries, unmeasured."""
    by_phase = {}
    for row in known:
        by_phase.setdefault(row["phase"], []).append(row)
    verdicts = []
    for phase in sorted(results):
        r = results[phase]
        entries = by_phase.get(phase, [])
        named = {e["item"]: e for e in entries if _bound(e["item"]) == -1}
        wild = [e for e in entries if _bound(e["item"]) != -1]
        v = {"phase": phase, "status": r["status"], "seconds": r.get("seconds"),
             "known": [], "new": [], "stale": [], "unmeasured": [],
             "items": list(r["items"]), "crash": r.get("crash", False),
             "log": r.get("log"), "tail": r.get("tail", [])}
        if r["status"] == "skip":
            v["unmeasured"] = [e["item"] for e in entries]
            v["verdict"] = "SKIP"
            verdicts.append(v)
            continue
        reds = list(r["items"])
        if r["status"] == "fail" and not reds:
            reds = ["*"]          # a failure whose output names no item
        unnamed = []
        for item in reds:
            if item in named:
                v["known"].append(item)
            else:
                unnamed.append(item)
        if unnamed and wild:
            bound = _bound(wild[0]["item"])
            if bound is None or len(unnamed) <= bound:
                v["known"].extend(unnamed)
                unnamed = []
        v["new"] = unnamed
        scope = r.get("scope")
        green = set(r.get("green") or [])
        for item, e in named.items():
            if item in reds:
                continue
            in_scope = scope is None or item in scope
            measured_green = item in green or (r.get("complete") and in_scope)
            if measured_green:
                v["stale"].append(item)
            else:
                v["unmeasured"].append(item)
        for e in wild:
            if r["status"] == "pass" and scope is None:
                v["stale"].append(e["item"])
        if v["new"] or v["stale"]:
            v["verdict"] = "NEW-RED" if v["new"] else "STALE-ENTRY"
        elif r["status"] == "fail":
            v["verdict"] = "KNOWN-RED"
        else:
            v["verdict"] = "PASS"
        if r.get("crash"):
            v["verdict"] += " (died)"
        verdicts.append(v)
    return verdicts


def render(verdicts, markdown=False):
    lines = []
    if markdown:
        lines.append("| phase | result | reds | first failing item | seconds |")
        lines.append("|---|---|---:|---|---:|")
    else:
        lines.append("%-34s %-22s %5s  %-60s %7s" % ("phase", "result", "reds",
                                                    "first failing item", "seconds"))
    for v in verdicts:
        reds = v["new"] + v["known"]
        first = (v["new"] or v["known"] or v["stale"] or [""])[0]
        if v["stale"] and not reds:
            first = "now green: " + v["stale"][0]
        secs = "" if v["seconds"] is None else str(v["seconds"])
        if markdown:
            lines.append("| %s | %s | %d | %s | %s |" % (v["phase"], v["verdict"], len(reds),
                                                       first.replace("|", "\\|"), secs))
        else:
            lines.append("%-34s %-22s %5d  %-60s %7s" % (v["phase"], v["verdict"],
                                                        len(reds), first[:60], secs))
    return lines


def details(verdicts):
    lines = []
    for v in verdicts:
        for item in v["new"]:
            lines.append("NEW RED      %s  %s" % (v["phase"], item))
        for item in v["stale"]:
            lines.append("NOW GREEN    %s  %s  (remove it from tools/ci_known_red.tsv)"
                         % (v["phase"], item))
    for v in verdicts:
        if v["unmeasured"]:
            lines.append("NOT MEASURED %s  %d known-red item(s) (%s)"
                         % (v["phase"], len(v["unmeasured"]),
                            "phase skipped" if v["status"] == "skip" else
                            "outside this run's scope or not reached"))
    return lines


def check(results_dir, only=None, summary=None, annotate=False, known_file=KNOWN_FILE,
          phase_file=PHASE_FILE, out=sys.stdout):
    phases = read_phases(phase_file)
    known = read_known(known_file, phases)
    results = load_results(results_dir, only)
    verdicts = judge(results, known)
    bad = [v for v in verdicts if v["new"] or v["stale"]]
    if annotate:
        # FIRST, before anything else can use up the per-step annotation
        # limit (GitHub keeps 10): one line per offending phase.
        for v in bad[:10]:
            what = ("new red: " + ", ".join(v["new"][:3])) if v["new"] else \
                   ("known-red entry now green: " + ", ".join(v["stale"][:3]))
            out.write("::error title=CI phase %s::%s\n" % (v["phase"], what))
    for line in render(verdicts):
        out.write(line + "\n")
    for line in details(verdicts):
        out.write(line + "\n")
    counts = {}
    for v in verdicts:
        key = v["verdict"].split()[0]
        counts[key] = counts.get(key, 0) + 1
    out.write("ci_known_red: %d phase(s): %s\n" % (len(verdicts), ", ".join(
        "%s %d" % (k, counts[k]) for k in sorted(counts))))
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write("## CI phases\n\n")
            f.write("\n".join(render(verdicts, markdown=True)) + "\n\n")
            det = details(verdicts)
            if det:
                f.write("```\n" + "\n".join(det) + "\n```\n\n")
            f.write("Known-red file: `tools/ci_known_red.tsv` (%d entries). A new red, "
                    "or an entry that is now green, fails the run.\n\n" % len(known))
    return 1 if bad else 0


def propose(results_dir, out=sys.stdout):
    phases = read_phases()
    known = read_known(KNOWN_FILE, phases)
    today = datetime.date.today().isoformat()
    for v in judge(load_results(results_dir), known):
        for item in v["new"]:
            out.write("\t".join((v["phase"], item, "OWNER", today, "FIRSTBAD",
                                 "proposed from a CI run; fill owner and first bad commit"))
                      + "\n")
    return 0


# --------------------------------------------------------------- scope
#
# THE CHANGED-ONLY SCOPE of the envelope phases (`tools/ci.sh --changed-from`).
# The two full SV sweeps take about 12 minutes each on a hosted runner, which
# is what kept a per-push gate out of reach.  A push can only make stale an
# envelope whose envelope file, recorded source or extractor it changed, so
# those are the ones checked; a changed extractor (or a changed sweep tool)
# selects the whole tier.  The long job sweeps everything.

TIER_TRIGGERS = {
    "python": ("extractors/python/",),
    "sv": ("extractors/sv/",),
}
SWEEP_TOOLS = ("harness/envelope_fresh.py", "harness/sv_round_trip.py",
               "tools/ci_known_red.py")


def _git(*args):
    import subprocess
    r = subprocess.run(["git"] + list(args), cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        raise ValueError("git %s: %s" % (" ".join(args), r.stderr.strip()))
    return r.stdout


def changed_files(base, worktree=False):
    """Paths changed since the merge base of BASE and HEAD (both sides of a
    rename), plus, with `worktree`, uncommitted and untracked paths.  In a
    shallow clone (CI fetches the push's base commit alone) there is no merge
    base to find, and the two trees are compared directly."""
    try:
        start = _git("merge-base", base, "HEAD").strip()
    except ValueError:
        start = _git("rev-parse", "--verify", base + "^{commit}").strip()
    out = set(_git("diff", "--name-only", "--no-renames", start, "HEAD").splitlines())
    if worktree:
        out |= set(_git("diff", "--name-only", "--no-renames").splitlines())
        out |= set(_git("diff", "--name-only", "--no-renames", "--cached").splitlines())
        out |= set(_git("ls-files", "--others", "--exclude-standard").splitlines())
    return sorted(out)


def envelope_scope(tier, files):
    """`None` for the whole tier, else the repo-relative envelopes to check."""
    if tier not in TIER_TRIGGERS:
        raise ValueError("no envelope tier %r (tiers: %s)" % (tier, ", ".join(TIER_TRIGGERS)))
    files = set(files)
    if any(f.startswith(TIER_TRIGGERS[tier]) or f in SWEEP_TOOLS for f in files):
        return None
    sys.path.insert(0, os.path.join(ROOT, "harness"))
    import envelope_fresh
    man = envelope_fresh.MANIFESTS[tier]
    import glob
    picked = []
    for envpath in sorted(glob.glob(os.path.join(ROOT, man["corpus"]), recursive=True)):
        rel = os.path.relpath(envpath, ROOT)
        hit = rel in files
        if not hit:
            try:
                with open(envpath, encoding="utf-8") as f:
                    env = json.load(f)
            except (OSError, ValueError):
                hit = True        # unreadable: let the sweep say so
            else:
                recorded = envelope_fresh._recorded_sources(env)
                for d in env.get("data_files") or []:
                    recorded.append(d.get("path") if isinstance(d, dict) else d)
                for r in recorded:
                    if not isinstance(r, str) or os.path.isabs(r):
                        continue
                    sib = os.path.relpath(os.path.join(os.path.dirname(envpath),
                                                       os.path.basename(r)), ROOT)
                    if os.path.normpath(r) in files or sib in files:
                        hit = True
                        break
        if hit:
            picked.append(rel)
    return picked


# --------------------------------------------------------------- self-test

def self_test():
    ok = bad = 0

    def expect(name, got, want):
        nonlocal ok, bad
        if got == want:
            ok += 1
            print("  ok   %s" % name)
        else:
            bad += 1
            print("  FAIL %s: got %r want %r" % (name, got, want))

    tmp = tempfile.mkdtemp(prefix="ci-known-red-selftest.")
    phase_file = os.path.join(tmp, "phases.tsv")
    with open(phase_file, "w") as f:
        f.write("# phase\tclass\tlane\nalpha\tfast\tinfra\nlake-build\tlong\tinfra\n"
                "sv-round-trip\tfast\tsv\nbeta\tfast\tinfra\n")

    def known(rows):
        p = os.path.join(tmp, "known.tsv")
        with open(p, "w") as f:
            f.write("# header\n")
            for r in rows:
                f.write("\t".join(r) + "\n")
        return p

    def run(results, known_rows):
        sink = open(os.devnull, "w")
        try:
            return check(results, known_file=known(known_rows), phase_file=phase_file, out=sink)
        finally:
            sink.close()

    def logfile(text):
        fd, p = tempfile.mkstemp(dir=tmp, suffix=".log")
        with os.fdopen(fd, "w") as f:
            f.write(text)
        return p

    unit_fail = ("FAIL: test_a (mod.Cls.test_a)\nERROR: test_b (mod.Cls)\n"
                 "Ran 5 tests in 0.1s\nFAILED (failures=1, errors=1)\n")
    entry = lambda phase, item: (phase, item, "infra", "2026-12-01", "abcdef1", "fixture")

    # 1. the parsers name items in both unittest spellings
    items, complete, _ = parse_unittest(unit_fail)
    expect("unittest items, 3.9 and 3.11+ spellings", items, ["Cls.test_a", "Cls.test_b"])
    expect("  ...and the run is complete", complete, True)
    lake = ("error: ./Examples/x/a.lean:3:0: unknown\n"
            "✖ [3/9] Building Examples.«system-verilog».b.proof\n"
            "Some required targets logged failures:\n- Examples.c.spec\n"
            "PROBE-GREEN Examples/d.lean\n")
    sv2 = ("fifo_d8_w32              XCHECK-FAIL: the cross-check does not agree\n"
           "XCHECK FAIL FALL_THROUGH=0,DEPTH=8 top: resolved metadata disagrees\n"
           "XCHECK ok   L=1 top\n"
           "array_oob                FAIL: refused, but not for Select:oob\n"
           "net_decl_driver          ERROR: runner2 failed (1):\n"
           "ERROR: run2: unsupported: unsupported process\n"
           "2 case(s) failed\n")
    items, complete, _ = parse_sv2(sv2)
    expect("sv2 case lines name cases; the cross-check's own XCHECK lines do not",
           items, ["fifo_d8_w32", "array_oob", "net_decl_driver"])
    expect("  ...and the run finished", complete, True)
    items, _, green = parse_lake(lake)
    expect("lake items from errors, marks and the failure list", items,
           ["Examples/x/a.lean", "Examples/system-verilog/b/proof.lean", "Examples/c/spec.lean"])
    expect("  ...and a probe measures green", green, ["Examples/d.lean"])

    # 2. a red that is in the file is KNOWN, and passes
    res = os.path.join(tmp, "r2")
    record(res, "alpha", 1, logfile(unit_fail))
    expect("known reds pass", run(res, [entry("alpha", "Cls.test_a"),
                                        entry("alpha", "Cls.test_b")]), 0)
    # 3. a red that is NOT in the file fails
    expect("a new red fails", run(res, [entry("alpha", "Cls.test_a")]), 1)
    # 4. an entry whose item is now green fails (complete run)
    expect("a now-green entry fails",
           run(res, [entry("alpha", "Cls.test_a"), entry("alpha", "Cls.test_b"),
                     entry("alpha", "Cls.test_c")]), 1)
    # 5. a passing phase makes every entry of it stale
    res5 = os.path.join(tmp, "r5")
    record(res5, "alpha", 0, logfile("Ran 5 tests in 0.1s\nOK\n"))
    expect("a passing phase with an entry fails", run(res5, [entry("alpha", "Cls.test_a")]), 1)
    expect("  ...and passes with no entry", run(res5, []), 0)
    # 6. an unmeasured entry decides nothing: skipped phase, or outside the scope
    res6 = os.path.join(tmp, "r6")
    record_skip(res6, "alpha", "not selected")
    expect("a skipped phase's entry is not judged", run(res6, [entry("alpha", "Cls.test_a")]), 0)
    scope = logfile("Examples/system-verilog/x.sv.json\n")
    record(res6, "sv-round-trip", 0, logfile("sv_round_trip: PASS\n"), scope_file=scope)
    expect("an entry outside the push's scope is not judged",
           run(res6, [entry("sv-round-trip", "Examples/system-verilog/y.sv.json")]), 0)
    expect("  ...but one inside it is",
           run(res6, [entry("sv-round-trip", "Examples/system-verilog/x.sv.json")]), 1)
    # 7. a harness that died measured only what it printed
    res7 = os.path.join(tmp, "r7")
    record(res7, "beta", 1, logfile("Traceback (most recent call last):\n  boom\n"))
    expect("a crash with no item is a new red", run(res7, []), 1)
    expect("  ...excused only by a * entry", run(res7, [entry("beta", "*")]), 0)
    # 8. lake-build: unbuilt is not green; a probe is
    res8 = os.path.join(tmp, "r8")
    record(res8, "lake-build", 1, logfile("error: ./Examples/x/a.lean:3:0: no\n"))
    expect("an unbuilt known-red module is not judged",
           run(res8, [entry("lake-build", "Examples/x/a.lean"),
                      entry("lake-build", "Examples/x/z.lean")]), 0)
    record(res8, "lake-build", 1,
           logfile("error: ./Examples/x/a.lean:3:0: no\nPROBE-GREEN Examples/x/z.lean\n"))
    expect("  ...a probed-green one is stale",
           run(res8, [entry("lake-build", "Examples/x/a.lean"),
                      entry("lake-build", "Examples/x/z.lean")]), 1)
    # 9. a bounded wildcard excuses up to N unnamed items, not more
    res9 = os.path.join(tmp, "r9")
    record(res9, "alpha", 1, logfile(unit_fail))
    expect("*<=2 excuses two reds", run(res9, [entry("alpha", "*<=2")]), 0)
    expect("*<=1 does not excuse two", run(res9, [entry("alpha", "*<=1")]), 1)
    # 10. the file is validated
    for name, rows in (("an unknown owner", [("alpha", "x", "nobody", "2026-12-01", "abcdef1", "n")]),
                       ("a bad date", [("alpha", "x", "infra", "12/01", "abcdef1", "n")]),
                       ("a bad commit", [("alpha", "x", "infra", "2026-12-01", "HEAD", "n")]),
                       ("an unknown phase", [("gamma", "x", "infra", "2026-12-01", "abcdef1", "n")]),
                       ("a duplicate", [entry("alpha", "x"), entry("alpha", "x")])):
        try:
            read_known(known(rows), read_phases(phase_file))
            expect("%s is refused" % name, "accepted", "refused")
        except ValueError:
            expect("%s is refused" % name, "refused", "refused")
    print("ci_known_red self-test: %d ok, %d failed" % (ok, bad))
    return 1 if bad else 0


# --------------------------------------------------------------- main

def main(argv=None):
    if argv is None:
        argv = sys.argv[1:]
    if argv == ["--self-test"]:
        return self_test()
    p = argparse.ArgumentParser(prog="ci_known_red.py")
    sub = p.add_subparsers(dest="cmd")
    r = sub.add_parser("record")
    r.add_argument("--results", required=True)
    r.add_argument("--phase", required=True)
    r.add_argument("--rc", type=int, required=True)
    r.add_argument("--log", required=True)
    r.add_argument("--seconds", type=int, default=None)
    r.add_argument("--scope", default=None)
    s = sub.add_parser("skip")
    s.add_argument("--results", required=True)
    s.add_argument("--phase", required=True)
    s.add_argument("--reason", default="skipped")
    c = sub.add_parser("check")
    c.add_argument("--results", required=True)
    c.add_argument("--phase", action="append", default=None)
    c.add_argument("--summary", default=None)
    c.add_argument("--annotate", action="store_true")
    pr = sub.add_parser("propose")
    pr.add_argument("--results", required=True)
    sub.add_parser("validate")
    ch = sub.add_parser("changed")
    ch.add_argument("--base", required=True)
    ch.add_argument("--worktree", action="store_true")
    sc = sub.add_parser("scope")
    sc.add_argument("--tier", required=True)
    sc.add_argument("--base", required=True)
    sc.add_argument("--worktree", action="store_true")
    a = p.parse_args(argv)
    try:
        if a.cmd == "changed":
            for path in changed_files(a.base, a.worktree):
                print(path)
            return 0
        if a.cmd == "scope":
            picked = envelope_scope(a.tier, changed_files(a.base, a.worktree))
            print("ALL" if picked is None else "\n".join(picked))
            return 0
        if a.cmd == "record":
            record(a.results, a.phase, a.rc, a.log, a.seconds, a.scope)
            return 0
        if a.cmd == "skip":
            record_skip(a.results, a.phase, a.reason)
            return 0
        if a.cmd == "check":
            return check(a.results, a.phase, a.summary, a.annotate)
        if a.cmd == "propose":
            return propose(a.results)
        if a.cmd == "validate":
            phases = read_phases()
            registered = registered_phases()
            missing = sorted(registered - set(phases))
            orphans = sorted(set(phases) - registered)
            for name in missing:
                print("ci_known_red: tools/ci.sh registers %r, which tools/ci_phases.tsv "
                      "does not list, so no selection reaches it" % name)
            for name in orphans:
                print("ci_known_red: tools/ci_phases.tsv lists %r, which tools/ci.sh "
                      "does not register" % name)
            rows = read_known(KNOWN_FILE, phases)
            smoke_bad = check_smoke(rows)
            for line in smoke_bad:
                print("ci_known_red: " + line)
            owners = {}
            for row in rows:
                owners[row["owner"]] = owners.get(row["owner"], 0) + 1
            print("ci_known_red: %d phases; %d known-red entries (%s)"
                  % (len(phases), len(rows),
                     ", ".join("%s %d" % (k, owners[k]) for k in sorted(owners)) or "none"))
            return 1 if (missing or orphans or smoke_bad) else 0
    except (OSError, ValueError) as e:
        print("ci_known_red: %s" % e, file=sys.stderr)
        return 2
    p.print_help(sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
