"""Check enum widths against both simulators and both symbolic runners.

IEEE 1800-2023 §§6.19, 6.24.1, 7.2, 7.4, 11.4.5 and 20.6.2.
Run from the repository root with the runner imports built.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
# Signal and point order follows enum_tb. Each vulnerable use is isolated so
# a refusal at one site cannot hide another site returning a frozen value.
FOLD = "ConversionExpression:default-point-fold"
BOUND = "$bits argument outside the declared-signal tier"
TOPS = {
    "enum_cast": (["y"], "ConversionExpression:parameter-dependent-width"),
    "enum_member": (["y"], "EnumValueSymbol:default-point-value"),
    "enum_fixed": (["y", "eq"], None),
    "enum_type_query": (["y"], FOLD),
    "enum_var_query": (["y"], FOLD),
    "enum_type_bound": (["y"], BOUND),
    "enum_var_bound": (["y"], BOUND),
    "enum_query_fixed": (["y", "z", "t", "v"], None),
    "enum_packed_alias": (["y"], FOLD),
    "enum_unpacked_alias": (["y"], "SysCall:$bits:type"),
    "enum_struct_bound": (["y"], BOUND),
    "enum_nested_fixed": (["p", "u", "y"], None),
}
WIDE = {
    "enum_wide_assign": (["y"], "ConversionExpression:parameter-dependent-width"),
    "enum_wide_comb": (["y"], "ConversionExpression:parameter-dependent-width"),
}


def run(argv, cwd, stdin=None):
    p = subprocess.run(argv, cwd=cwd, input=stdin, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout


def reference(work, tops, tb):
    xrun = os.environ.get("SV_XRUN", "xrun")
    files = [HERE / (name + ".sv") for name in (*tops, tb)]
    print(run(["iverilog", "-V"], work).splitlines()[0])
    print(run([xrun, "-version"], work).splitlines()[0])
    run(["iverilog", "-g2012", "-s", tb, "-o", "sim", *files], work)
    iv = run(["vvp", "sim"], work)
    xc = run([xrun, "-sv", "-q", "-timescale", "1ns/1ps", "-top", tb,
              *files], work)

    def rows(text):
        return [s.split()[1:] for s in text.splitlines() if s.startswith("ROW ")]

    result = rows(iv)
    columns = 1 + 2 * sum(len(v) for v, _ in tops.values())
    if not result or result != rows(xc) or any(len(r) != columns for r in result):
        raise SystemExit(f"missing rows or simulator disagreement\n{iv}\n{xc}")
    for row in result:
        print("ROW", *row)
    return result


def short_rows(work):
    result = reference(work, TOPS, "enum_tb")
    if [r[0] for r in result] != "000 001 101 111 x01 z01 0x1 0z1 00x 00z".split():
        raise SystemExit("unexpected stimulus")
    if result[2][1:5] != ["001", "101", "1", "0"]:
        raise SystemExit("missing cast and member witnesses")
    if result[2][9:17] != ["010", "011"] * 2 + ["001", "101"] * 2:
        raise SystemExit("missing query and declaration witnesses")
    if result[2][25:31] != ["100", "110", "100", "110", "0101", "1101"]:
        raise SystemExit("missing nested enum witnesses")
    return result


def wide_rows(work):
    result = reference(work, WIDE, "enum_wide_tb")
    if len(result) != 26 or result[2] != ["10000000", "00000000", "10000000",
                                         "00000000", "10000000"]:
        raise SystemExit("missing overridden-width cast witnesses")
    for a, d5, d8, c5, c8 in result:
        if d5 != c5 or d8 != c8 or d8 != a or d5 != "000" + a[-5:]:
            raise SystemExit("unexpected enum width or state bits")
    return result


def extract(top, env):
    run([sys.executable, "extractors/sv/extract.py", "--top", top, "-o", env,
         HERE / f"{top}.sv"], Path.cwd())


def requests(work, tops, rows, param, bindings, commands, checks):
    offset = 1
    for top, (signals, tag) in tops.items():
        env = work / f"{top}.sv.json"
        extract(top, env)
        path = work / f"{top}.cases.json"
        cases = []
        for n in bindings:
            point = f"{top}_{n}"
            width = n if top == "enum_member" else len(rows[0][0])
            cases.append(dict(name=point, params={param: n}, signals=signals,
                              stimulus=[{"a": row[0][-width:]} for row in rows]))
            commands.append(f"{env}\t{path}\t{point}\tsrc\n")
            expected = [r[offset:offset+len(signals)] for r in rows]
            offset += len(signals)
            checks.append((point, tag, signals, expected))
        path.write_text(json.dumps({"cases": cases}))

    if offset != len(rows[0]):
        raise SystemExit("unconsumed reference columns")


def check(work):
    commands, checks = [], []
    requests(work, TOPS, short_rows(work), "N", (2, 3), commands, checks)
    requests(work, WIDE, wide_rows(work), "W", (5, 8), commands, checks)
    errors = []
    for runner in ("runner_ecanon", "runner2"):
        result = run(["lake", "env", "lean", "--run", f"harness/sv/{runner}.lean",
                      "--server"], Path.cwd(), "".join(commands))
        records = [s for s in result.split("\n") if s.startswith("SVBATCH-RECORD ")]
        if len(records) != len(checks):
            raise SystemExit(result)
        for (point, tag, signals, expected), rec in zip(checks, records):
            if (tag and rec.startswith("SVBATCH-RECORD 1\t") and "ERROR:" in rec
                    and tag in rec and "CYCLE " not in rec):
                print(runner, point, "refused", tag)
                continue
            actual = []
            for field in rec.split("\x1f"):
                if field.startswith("CYCLE "):
                    values = dict(item.split("=", 1) for item in field.split()[2:])
                    if int(field.split()[1]) != len(actual):
                        raise SystemExit(f"{point} out-of-order cycle in {rec}")
                    actual.append([values[name] for name in signals])
            if tag or not rec.startswith("SVBATCH-RECORD 0\t") or actual != expected:
                errors.append(f"{runner} {point} expected {tag or expected}, got {rec}")
            else:
                print(runner, point, "MATCH", len(actual))
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
