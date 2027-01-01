"""IEEE 1800-2023 §§13.4 and 23.9. Run at the repository root."""
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def oracle(work):
    def run(*cmd):
        return subprocess.run(cmd, check=True, timeout=60, cwd=work, text=True,
                              stdout=subprocess.PIPE).stdout

    def rows(log):
        result = [line.split()[1:] for line in log.splitlines() if line.startswith("ROW ")]
        if [(a, b) for a, b, *_ in result] != list(itertools.product("01xz", repeat=2)):
            raise SystemExit("incomplete four-state sweep")
        if not any(y != p for a, b, y, p, bypass, q in result):
            raise SystemExit("child and parent must disagree on some inputs")
        return result

    sources = [HERE / "function_scope.sv", HERE / "tb.sv"]
    print(run("iverilog", "-V").splitlines()[0])
    run("iverilog", "-g2012", "-s", "tb", "-o", "sim", *sources)
    values = rows(run("vvp", "sim"))
    if shutil.which("xrun"):
        print(run("xrun", "-version").splitlines()[0])
        if values != rows(run("xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                              "-top", "tb", *sources)):
            raise SystemExit("simulator disagreement")
    return values


def check(work):
    rows = oracle(work)
    cases = work / "cases.json"
    stimulus = [dict(a=a, b=b) for a, b, *_ in rows]
    cases.write_text(json.dumps({"cases": [
        dict(name=f"select{use}", params={"USE_CHILD": use}, signals=["y", "parent_y"],
             stimulus=stimulus) for use in (0, 1)]}))
    requests = []
    for mode in ([], ["--retain-proc-rewrites"]):
        envelope = work / f"scope{len(mode)}.sv.json"
        subprocess.run([sys.executable, "extractors/sv/extract.py", "--top", "function_scope",
                        *mode, "-o", envelope, HERE / "function_scope.sv"], check=True, timeout=60)
        requests.extend(f"{envelope}\t{cases}\tselect{use}\tsrc\n" for use in (0, 1))
    result = subprocess.run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                             "--server"], input="".join(requests), text=True, capture_output=True,
                            check=True, timeout=180)
    records = [r for r in result.stderr.split("\n") if r.startswith("SVBATCH-RECORD ")]
    if len(records) != len(requests):
        raise SystemExit(result.stderr)
    for index, record in enumerate(records):
        status, payload = record.split("\t", 1)
        got = [s for s in payload.split("\x1f") if s.startswith("CYCLE ")]
        if index % 2:
            if (status != "SVBATCH-RECORD 1" or got
                    or "CallExpression:user-function" not in payload):
                raise SystemExit(f"child call escaped its declaration scope: {record}")
        else:
            want = [f"CYCLE {i} y={y} parent_y={p}"
                    for i, (_, _, _, _, y, p) in enumerate(rows)]
            if status != "SVBATCH-RECORD 0" or got != want:
                raise SystemExit(f"inactive child or parent call failed: {record}")
    print("Both extraction modes preserved parent calls and guarded selected child calls")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory).resolve())
