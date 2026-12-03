#!/usr/bin/env python3
"""Keep timed self-check failures visible to the conformance scoreboard."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sv_diff_test import check_row


def main():
    row = {"name": "negative-self-check", "expect": "match"}
    ok, detail = check_row(
        row,
        None,
        None,
        {"status": "ok", "lines": ["FAIL: observed negative result"]},
        ["PASS"],
    )
    assert not ok
    assert "model=ok" in detail
    assert "FAIL: observed negative result" in detail
    print("timed runner contract: FAIL output is reported as DIVERGE")


if __name__ == "__main__":
    main()
