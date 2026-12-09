#!/usr/bin/env python3
"""Emit the target groups used by the CI library build.

The TSV form is consumed by tools/ci.sh. The JSON form is consumed by the
scheduled matrix job. Keeping both forms here prevents the local and hosted
builds from drifting apart.
"""

import argparse
import json
import os
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def groups():
    result = [{"id": "lib-LeanModels", "lane": "lib",
               "targets": ["LeanModels"]}]
    examples = ROOT / "Examples"
    for group_dir in sorted(p for p in examples.iterdir() if p.is_dir()):
        name = group_dir.name
        if name == "system-verilog":
            lane = "sv"
        elif name in ("mixed-signal", "spice", "verilog-a"):
            lane = "spice"
        else:
            lane = name
        if name == "python":
            for example in sorted(p for p in group_dir.iterdir() if p.is_dir()):
                targets = sorted(str(p.relative_to(ROOT)) for p in example.rglob("*.lean"))
                if targets:
                    result.append({"id": "python-" + example.name,
                                   "lane": "python", "targets": targets})
            continue
        targets = sorted(str(p.relative_to(ROOT)) for p in group_dir.rglob("*.lean"))
        if targets:
            result.append({"id": lane + "-" + name, "lane": lane,
                           "targets": targets})
    result.extend([
        {"id": "python-leanmodels-run", "lane": "python", "targets": ["leanmodels-run"]},
        {"id": "spice-circuit-dc-runner", "lane": "spice", "targets": ["circuit-dc-runner"]},
        {"id": "c-c-torture-run", "lane": "c", "targets": ["c-torture-run"]},
    ])
    return result


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    values = groups()
    try:
        if args.json:
            print(json.dumps({"include": values}, separators=(",", ":")))
        else:
            for value in values:
                print(value["lane"] + "\t" + " ".join(value["targets"]))
    except BrokenPipeError:
        return 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
