#!/usr/bin/env python3
"""Write the result record for one scheduled library target group."""

import argparse
import json
import os
import re


def first_target(log):
    with open(log, encoding="utf-8", errors="replace") as source:
        text = source.read()
    match = re.search(r"^error: (\S+\.lean)(?::\d+)?", text, re.M)
    return match.group(1) if match else "*"


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--group", required=True)
    parser.add_argument("--log", required=True)
    parser.add_argument("--rc", required=True, type=int)
    parser.add_argument("--seconds", required=True, type=int)
    parser.add_argument("--output", required=True)
    parser.add_argument("--target-results")
    args = parser.parse_args(argv)
    items = []
    if args.target_results and os.path.exists(args.target_results):
        with open(args.target_results, encoding="utf-8") as source:
            target_results = json.load(source)
        items = [row["target"] for row in target_results if row.get("rc", 1) != 0]
    if not items and args.rc != 0:
        items = [first_target(args.log)]
    result = {
        "phase": "lake-build/" + args.group,
        "group": args.group,
        "status": "pass" if args.rc == 0 else "fail",
        "rc": args.rc,
        "seconds": args.seconds,
        "items": items,
        "complete": True,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
    with open(args.output, "w", encoding="utf-8") as output:
        json.dump(result, output, indent=2)
        output.write("\n")
    return args.rc


if __name__ == "__main__":
    raise SystemExit(main())
