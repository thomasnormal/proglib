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
    args = parser.parse_args(argv)
    result = {
        "phase": "lake-build/" + args.group,
        "group": args.group,
        "status": "pass" if args.rc == 0 else "fail",
        "rc": args.rc,
        "seconds": args.seconds,
        "items": [] if args.rc == 0 else [first_target(args.log)],
        "complete": True,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.output)), exist_ok=True)
    with open(args.output, "w", encoding="utf-8") as output:
        json.dump(result, output, indent=2)
        output.write("\n")
    return args.rc


if __name__ == "__main__":
    raise SystemExit(main())
