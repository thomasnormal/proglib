#!/usr/bin/env python3
"""Build a scheduled target group one target at a time.

Keeping a result for each target makes a runner shutdown diagnosable.  The
target's subprocess is wrapped by a small Python resource probe so the next run
has actual RSS measurements to guide the shard split.
"""

import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path


_TIMED_RUNNER = (
    "import resource, subprocess, sys; "
    "completed = subprocess.run(sys.argv[2:], check=False); "
    "print('ci_build_group_peak_rss_kb=%d' % "
    "resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, file=sys.stderr); "
    "raise SystemExit(completed.returncode)"
)


def _time_stats(log_path):
    """Read the per-target RSS measurement from the target log."""
    text = log_path.read_text(encoding="utf-8", errors="replace")
    matches = re.findall(
        r"^ci_build_group_peak_rss_kb=(\d+)\s*$",
        text,
        re.MULTILINE,
    )
    # Compiler diagnostics share the artifact with the wrapper.  The wrapper
    # emits its marker after the child exits, so the final marker is authoritative.
    return int(matches[-1]) if matches else None


def _write_results(results_path, results):
    results_path = Path(results_path)
    results_path.parent.mkdir(parents=True, exist_ok=True)
    results_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


def build_group(targets, log_dir, results_path):
    log_dir = Path(log_dir)
    log_dir.mkdir(parents=True, exist_ok=True)
    results = []
    _write_results(results_path, results)
    for index, target in enumerate(targets):
        target_log = log_dir / ("%04d.log" % index)
        started = time.monotonic()
        print("start target=%s" % target, flush=True)
        with target_log.open("w", encoding="utf-8") as output:
            # Keep stdout/stderr and the wrapper's resource report together.  The
            # artifact therefore retains compiler diagnostics on both success
            # and failure, while the result row exposes the peak RSS used to
            # choose the next shard split.
            command = [sys.executable, "-c", _TIMED_RUNNER, "ci-build-group",
                       "lake", "-q", "--log-level=error", "build", target]
            completed = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT,
                                       check=False)
        elapsed = int(round(time.monotonic() - started))
        peak_rss_kb = _time_stats(target_log)
        row = {"target": target,
               "status": "pass" if completed.returncode == 0 else "fail",
               "rc": completed.returncode,
               "seconds": elapsed,
               "peak_rss_kb": peak_rss_kb}
        results.append(row)
        _write_results(results_path, results)
        print("finished target=%s rc=%d seconds=%d peak_rss_kb=%s" %
              (target, row["rc"], row["seconds"],
               row["peak_rss_kb"] if row["peak_rss_kb"] is not None else "unknown"),
              flush=True)
    return 0 if all(row["rc"] == 0 for row in results) else 1


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--targets-json", required=True)
    parser.add_argument("--log-dir", required=True)
    parser.add_argument("--results", required=True)
    args = parser.parse_args(argv)
    targets = json.loads(args.targets_json)
    if not isinstance(targets, list) or not all(isinstance(target, str) for target in targets):
        parser.error("--targets-json must be a JSON array of target names")
    return build_group(targets, args.log_dir, args.results)


if __name__ == "__main__":
    raise SystemExit(main())
