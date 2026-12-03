#!/usr/bin/env python3
"""Run the eleven admitted aggregate-member neighbour rows."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
ROWS = [
    ("plain-unpacked-integral", "unpacked_struct_integral_fields"),
    ("nested-struct", "nested_struct_initializers"),
    ("whole-struct-copy", "unpacked_struct_copy"),
    ("flat-pattern", "unpacked_struct_pattern"),
    ("keyed-pattern", "unpacked_struct_keyed_pattern"),
    ("nested-pattern", "unpacked_struct_nested_pattern"),
    ("fixed-array-initializer", "fixed_array_struct_initializer"),
    ("fixed-array-pattern", "fixed_array_struct_pattern"),
    ("fixed-array-copy", "fixed_array_struct_self_copy"),
    ("array-field-default", "struct_array_field_default"),
    ("array-field-ordering", "struct_array_ordering_with_field"),
]


def main():
    with tempfile.NamedTemporaryFile(mode="w", suffix=".txt") as listing:
        for _, name in ROWS:
            listing.write(
                f"Examples/system-verilog/{name}/{name}.sv.json\n")
        listing.flush()
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "harness/sv/conformance/runner.lean",
             "--batch", listing.name], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(result.stdout)
    statuses = [line for line in result.stdout.splitlines()
                if line.startswith("=== END ")]
    if len(statuses) != len(ROWS) or any("status=ok" not in line for line in statuses):
        raise RuntimeError(result.stdout)
    for (label, _), line in zip(ROWS, statuses):
        print(f"{label}: PASS ({line.rsplit('status=', 1)[-1]})")
    print("11 aggregate-member neighbour rows PASS")


if __name__ == "__main__":
    main()
