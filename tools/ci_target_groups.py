#!/usr/bin/env python3
"""Emit the target groups used by the CI library build.

The TSV form is consumed by tools/ci.sh. The JSON form is consumed by the
scheduled matrix job. Keeping both forms here prevents the local and hosted
builds from drifting apart.
"""

import argparse
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SV_HEAVY_BYTES = 30_000
# Keep ordinary SV groups below the hosted runner's observed cancellation
# window.  Heavy targets remain singleton groups.  The build helper records
# per-target time and RSS so this can be tuned from the farm without dropping
# any target.
SV_SHARD_COUNT = 16


def _target_weight(path):
    """Use source size as a stable first estimate of elaboration cost.

    The build helper records actual per-target RSS and elapsed time.  Source
    size is only used to keep the known large targets out of the shared
    shards before those measurements exist on a fresh runner.
    """
    return path.stat().st_size


def _target_id(path):
    relative = path.relative_to(ROOT).with_suffix("")
    return "-".join(relative.parts).replace("_", "-")


def _system_verilog_groups(group_dir):
    targets = sorted(group_dir.rglob("*.lean"))
    heavy = [path for path in targets if _target_weight(path) >= SV_HEAVY_BYTES]
    ordinary = [path for path in targets if path not in set(heavy)]

    groups = [{"id": "sv-system-verilog-heavy-" + _target_id(path),
               "lane": "sv", "targets": [str(path.relative_to(ROOT))]}
              for path in heavy]

    # Greedy weighted bins keep the ordinary targets balanced while retaining
    # a deterministic order.  A fixed number of bins keeps the matrix well
    # below GitHub's 256-job limit even as the fixture suite grows.
    bins = [[] for _ in range(SV_SHARD_COUNT)]
    weights = [0] * SV_SHARD_COUNT
    for path in sorted(ordinary, key=lambda item: (-_target_weight(item), str(item))):
        index = min(range(SV_SHARD_COUNT), key=lambda item: (weights[item], item))
        bins[index].append(path)
        weights[index] += _target_weight(path)
    for index, paths in enumerate(bins):
        if paths:
            groups.append({"id": "sv-system-verilog-shard-%02d" % index,
                           "lane": "sv",
                           "targets": [str(path.relative_to(ROOT))
                                       for path in sorted(paths)]})
    return groups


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
        if name == "system-verilog":
            result.extend(_system_verilog_groups(group_dir))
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
