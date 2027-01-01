"""Check the packed enum array fixture and fixed package control from the repo root."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def run(argv, cwd, stdin=None):
    p = subprocess.run(argv, cwd=cwd, input=stdin, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout)
    return p.stdout


def reference(work):
    xrun = os.environ.get("SV_XRUN", "xrun")
    files = [HERE / f"packed_enum_{name}.sv" for name in ("width", "fixed", "local", "count", "tb")]
    print(run(["iverilog", "-V"], work).splitlines()[0])
    print(run([xrun, "-version"], work).splitlines()[0])
    run(["iverilog", "-g2012", "-s", "packed_enum_tb", "-o", "sim", *files], work)
    iv = run(["vvp", "sim"], work)
    xc = run([xrun, "-sv", "-q", "-timescale", "1ns/1ps", "-top", "packed_enum_tb",
              *files], work)

    def rows(text):
        return [s.split() for s in text.splitlines() if s.startswith("ROW ")]

    result = rows(iv)
    if len(result) != 8 or result != rows(xc) or any(len(r) != 10 for r in result):
        raise SystemExit(f"missing rows or simulator disagreement\n{iv}\n{xc}")
    if [r[1] for r in result] != ["000000", "100000", "010000", "100001",
                                  "x00000", "0z0000", "000x00", "00000z"]:
        raise SystemExit("unexpected stimulus")
    if result[1][2:] != ["0", "1", "0", "0", "0", "1", "0", "1"] or any(
            r[2:4] * 2 != r[6:10] for r in result):
        raise SystemExit("missing high-bit witness")
    for row in result:
        print(*row)
    return result


def check(work):
    rows = reference(work)
    commands, checks = [], []
    for label, retained in (("width", False), ("fixed", False),
                            ("local", False), ("local", True),
                            ("count", False), ("count", True)):
        top = "packed_enum_" + label
        name = top + ("_retained" if retained else "")
        env = work / f"{name}.sv.json"
        flags = ["--retain-proc-rewrites"] if retained else []
        run([sys.executable, "extractors/sv/extract.py", "--top", top, *flags,
             "-o", env, HERE / f"{top}.sv"], Path.cwd())
        cases = []
        path = work / f"{name}.cases.json"
        for n in (2, 3):
            point = f"{name}_{n}"
            cases.append(dict(name=point, params={"N": n}, signals=["y"],
                              stimulus=[{"a": row[1][-2*n:]} for row in rows]))
            commands.append(f"{env}\t{path}\t{point}\tsrc\n")
            column = {"width": 0, "fixed": 2, "local": 4, "count": 6}[label] + n
            checks.append((label, point, [row[column] for row in rows]))
        path.write_text(json.dumps({"cases": cases}))

    result = run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                  "--server"], Path.cwd(), "".join(commands))
    records = [s for s in result.split("\n") if s.startswith("SVBATCH-RECORD ")]
    if len(records) != len(checks):
        raise SystemExit(result)
    for (label, point, expected), rec in zip(checks, records):
        if label in ("local", "count"):
            if not rec.startswith("SVBATCH-RECORD 1\tERROR: instantiateE2: VariableDeclStatement:type:"):
                raise SystemExit(f"{point} missing local refusal: {rec}")
            print(point, "refused local packed enum width")
        elif label == "width":
            if not (rec.startswith("SVBATCH-RECORD 1\tERROR: instantiateE2:")
                    and "VariableSymbol:type" in rec and "(pair)" in rec):
                raise SystemExit(f"{point} missing packed enum refusal: {rec}")
            print(point, "refused varying packed enum width")
        else:
            actual = [v.split(" y=")[-1] for v in rec.split("\x1f") if v.startswith("CYCLE ")]
            if not rec.startswith("SVBATCH-RECORD 0\t") or actual != expected:
                raise SystemExit(f"{point} expected {expected}, got {rec}")
            print(point, "MATCH", len(actual))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
