#!/usr/bin/env python3
"""Validate the complete result set for one CI workflow lane.

The per-phase checker deliberately permits entries from the known-red ledger.
The workflow aggregate has a stronger job-level contract.  Every selected
phase must have a result, and every phase must be green or an explicit skip.
The aggregate also fails when the producing job was failed, cancelled, or
timed out, even when an artifact from an earlier phase exists.
"""

import argparse
import json
import os
import sys
import subprocess

import ci_known_red

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PHASE_FILE = os.path.join(ROOT, "tools", "ci_phases.tsv")


def phase_classes():
    result = {}
    with open(PHASE_FILE, encoding="utf-8") as source:
        for line in source:
            line = line.rstrip("\n")
            if not line or line.startswith("#") or line.startswith("phase\t"):
                continue
            phase, klass, _lane = line.split("\t")
            result[phase] = klass
    return result


def expected_phases(kind):
    classes = phase_classes()
    wanted = {"fast"} if kind == "fast" else {"fast", "long"}
    return {phase for phase, klass in classes.items() if klass in wanted}


def expected_groups():
    output = subprocess.check_output(
        [sys.executable, os.path.join(ROOT, "tools", "ci_target_groups.py"), "--json"],
        text=True)
    return {entry["id"] for entry in json.loads(output)["include"]}


def _result_files(directory):
    """Read phase records, including bundles, and expose malformed files.

    Artifact downloads can contain either one phase record per JSON file or a
    JSON list of phase records.  Auxiliary per-target lists are deliberately
    named ``*.targets.json`` and are not phase records.  Every other malformed
    JSON shape is turned into a synthetic failed phase so aggregation reports
    the file instead of silently dropping it.
    """
    if not directory or not os.path.isdir(directory):
        return {}
    found = {}

    def add_record(record, label):
        if (isinstance(record, dict) and record.get("phase") and
                isinstance(record.get("status"), str) and
                isinstance(record.get("items"), list)):
            found[record["phase"]] = record
            return
        phase = "__invalid_result__/" + label
        missing = []
        if not isinstance(record, dict):
            reason = "JSON list entry is not a phase record"
        else:
            for key in ("phase", "status", "items"):
                if key not in record:
                    missing.append(key)
            reason = "phase record missing required fields: " + ", ".join(missing)
        found[phase] = {
            "phase": phase, "status": "fail", "rc": 2,
            "seconds": None,
            "items": [reason + ": " + label],
            "tail": [],
        }

    for root, _dirs, names in os.walk(directory):
        for name in names:
            if not name.endswith(".json"):
                continue
            path = os.path.join(root, name)
            relative = os.path.relpath(path, directory)
            try:
                with open(path, encoding="utf-8") as source:
                    value = json.load(source)
            except (OSError, ValueError) as error:
                phase = "__invalid_result__/" + relative
                found[phase] = {
                    "phase": phase, "status": "fail", "rc": 2,
                    "seconds": None,
                    "items": ["could not read %s: %s" % (relative, error)],
                    "tail": [],
                }
                continue

            if isinstance(value, dict):
                add_record(value, relative)
                continue

            if isinstance(value, list) and name.endswith(".targets.json"):
                # ci_build_group writes this auxiliary list for the more useful
                # per-target diagnostics.  ci_group_build.py writes the actual
                # phase record beside it.
                continue

            if isinstance(value, list):
                records = value or [None]
                for index, record in enumerate(records):
                    add_record(record, "%s#%d" % (relative, index))
                continue

            phase = "__invalid_result__/" + relative
            found[phase] = {
                "phase": phase, "status": "fail", "rc": 2,
                "seconds": None,
                "items": ["JSON result has unknown shape: " + relative],
                "tail": [],
            }
    return found


def _known_red_phases(directory):
    """Return phases whose failed results are fully covered by the ledger.

    Phase-level checking remains the authority for deciding whether a red is
    new or stale.  The aggregate must use the same verdict, otherwise a
    pre-existing red can make the job fail again after the phase checker has
    correctly accepted it.
    """
    # Use the aggregate reader so bundled phase records and malformed files
    # receive the same normalization as the later completeness checks.
    results = _result_files(directory)
    known = ci_known_red.read_known()
    return {verdict["phase"] for verdict in ci_known_red.judge(results, known)
            if verdict["verdict"] == "KNOWN-RED"}


def _red_verdicts(directory):
    results = _result_files(directory)
    known = ci_known_red.read_known()
    return {verdict["phase"]: verdict
            for verdict in ci_known_red.judge(results, known)}


def _last_error_line(result):
    lines = result.get("tail") or []
    matching = [line.strip() for line in lines
                if line.strip() and any(word in line.lower()
                                        for word in ("error", "failed", "failure"))]
    return matching[-1] if matching else (lines[-1].strip() if lines else "")


def evaluate_lane(kind, job_result, directory, active, excluded=None):
    expected = expected_phases(kind) - set(excluded or ())
    if kind == "fast" and active:
        expected.add("lean-smoke-build")
    results = _result_files(directory)
    known_red = _known_red_phases(directory)
    verdicts = _red_verdicts(directory)
    failures = []
    if job_result == "skipped":
        if active:
            failures.append({"phase": kind, "item": "job result skipped",
                             "rc": None, "seconds": None})
        return {"kind": kind, "job_result": job_result, "phases": [],
                "failures": failures}
    if job_result != "success":
        failures.append({"phase": kind, "item": "job result " + job_result,
                         "rc": None, "seconds": None})
    missing = sorted(expected - set(results))
    for phase in missing:
        failures.append({"phase": phase, "item": "missing phase result",
                         "rc": None, "seconds": None})
    phase_rows = []
    for phase in sorted(set(results) - expected):
        if phase.startswith("__invalid_result__/"):
            result = results[phase]
            failures.append({"phase": phase,
                             "item": (result.get("items") or ["*"])[0],
                             "rc": result.get("rc"),
                             "seconds": result.get("seconds")})
    for phase in sorted(expected & set(results)):
        result = results[phase]
        status = result.get("status")
        row = {"phase": phase, "status": status,
               "rc": result.get("rc"), "seconds": result.get("seconds"),
               "items": list(result.get("items") or []),
               "last_error": _last_error_line(result)}
        phase_rows.append(row)
        if status == "fail":
            if phase in known_red:
                row["known_red"] = True
                row["known_items"] = list(verdicts.get(phase, {}).get("known") or [])
            else:
                item = row["items"][0] if row["items"] else "*"
                row["new_red"] = True
                failures.append({"phase": phase, "item": item,
                                 "rc": result.get("rc"),
                                 "seconds": result.get("seconds"),
                                 "last_error": row["last_error"]})
        elif status not in ("pass", "skip"):
            failures.append({"phase": phase, "item": "invalid phase status " + str(status),
                             "rc": result.get("rc"),
                             "seconds": result.get("seconds")})
    return {"kind": kind, "job_result": job_result, "phases": phase_rows,
            "failures": failures}


def aggregate(event, fast_result, fast_dir, long_result, long_dir,
              group_result="skipped", group_dir=""):
    fast_active = event in ("push", "pull_request")
    long_active = event in ("schedule", "workflow_dispatch")
    lanes = [evaluate_lane("fast", fast_result, fast_dir, fast_active),
             evaluate_lane("long", long_result, long_dir, long_active,
                           excluded={"lake-build"})]
    if long_active:
        group_failures = []
        if group_result != "success":
            group_failures.append({"phase": "lake-build/groups",
                                   "item": "job result " + group_result,
                                   "rc": None, "seconds": None})
        groups = _result_files(group_dir)
        expected = expected_groups()
        seen = {result.get("group") for result in groups.values()}
        for group in sorted(expected - seen):
            group_failures.append({"phase": "lake-build/" + group,
                                   "item": "missing group result",
                                   "rc": None, "seconds": None})
        for result in groups.values():
            if result.get("phase", "").startswith("__invalid_result__/"):
                group_failures.append({
                    "phase": result["phase"],
                    "item": (result.get("items") or ["*"])[0],
                    "rc": result.get("rc"),
                    "seconds": result.get("seconds")})
            elif result.get("status") == "fail":
                group_failures.append({
                    "phase": result.get("phase", "lake-build/unknown"),
                    "item": (result.get("items") or ["*"])[0],
                    "rc": result.get("rc"),
                    "seconds": result.get("seconds")})
        lanes.append({"kind": "groups", "job_result": group_result,
                      "phases": [], "failures": group_failures})
    failures = [failure for lane in lanes for failure in lane["failures"]]
    return {"status": "failure" if failures else "success",
            "lanes": lanes, "failures": failures}


def write_summary(summary_path, report):
    if not summary_path:
        return
    with open(summary_path, "a", encoding="utf-8") as output:
        output.write("## CI aggregate\n\n")
        output.write("**%s**\n\n" % report["status"])
        if report["failures"]:
            output.write("| phase | first failing target | exit code | elapsed seconds |\n")
            output.write("|---|---|---:|---:|\n")
            for failure in report["failures"]:
                output.write("| %s | %s | %s | %s |\n" % (
                    failure["phase"], failure["item"],
                    failure["rc"] if failure["rc"] is not None else "",
                    failure["seconds"] if failure["seconds"] is not None else ""))
        else:
            output.write("Every selected phase produced a green or explicit skip result.\n")


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--event", required=True)
    parser.add_argument("--fast-result", required=True)
    parser.add_argument("--fast-results", required=True)
    parser.add_argument("--long-result", required=True)
    parser.add_argument("--long-results", required=True)
    parser.add_argument("--group-result", default="skipped")
    parser.add_argument("--group-results", default="")
    parser.add_argument("--output", required=True)
    parser.add_argument("--summary")
    args = parser.parse_args(argv)
    report = aggregate(args.event, args.fast_result, args.fast_results,
                       args.long_result, args.long_results,
                       args.group_result, args.group_results)
    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
    with open(args.output, "w", encoding="utf-8") as output:
        json.dump(report, output, indent=2)
        output.write("\n")
    write_summary(args.summary, report)
    if report["status"] != "success":
        for failure in report["failures"]:
            print("CI aggregate failure: %s: %s" %
                  (failure["phase"], failure["item"]), file=sys.stderr)
        return 1
    print("CI aggregate: complete")
    return 0


if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(__file__))
    raise SystemExit(main())
