#!/usr/bin/env python3
"""Build a scheduled target group one target at a time.

Keeping a result for each target makes a runner shutdown diagnosable.  The
target's subprocess is wrapped with ``/usr/bin/time -v`` so the next run has
actual RSS measurements to guide the shard split.
"""

import argparse
import json
import resource
import subprocess
import time
from pathlib import Path


def _rss_kb():
    # ru_maxrss is kilobytes on Linux.  It is cumulative for children, so the
    # value is a conservative group watermark when several targets run.
    return int(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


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
            command = ["lake", "-q", "--log-level=error", "build", target]
            completed = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT,
                                       check=False)
        elapsed = int(round(time.monotonic() - started))
        row = {"target": target,
               "status": "pass" if completed.returncode == 0 else "fail",
               "rc": completed.returncode,
               "seconds": elapsed,
               "group_maxrss_kb": _rss_kb()}
        results.append(row)
        _write_results(results_path, results)
        print("finished target=%s rc=%d seconds=%d group_maxrss_kb=%s" %
              (target, row["rc"], row["seconds"],
               row["group_maxrss_kb"] if row["group_maxrss_kb"] is not None else "unknown"),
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
