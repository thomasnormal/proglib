#!/usr/bin/env python3
"""IEEE 1800-2023 §§6.18, 7.2.1, 7.4.1, 23.10. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

# The package deliberately shadows the module's overridable N.
# Field type, packed struct array, widths at N=2 and N=3.
FIELDS = [
    ("logic [2*N-1:0]", True, (4, 6)),
    ("unit_t [N-1:0]", True, (4, 6)),
    ("p::unit_t [N-1:0]", True, (4, 6)),
    ("p::unit_t [0:N-1]", True, (4, 6)),
    ("word_t", True, (4, 6)),
    ("p::unit_t [1:0]", True, (4, 4)),
    ("logic [2*N-1:0]", False, (4, 6)),
]
PAIRS = [
    ("00000000", "0"), ("00100000", "1"), ("01011010", "1"), ("10001111", "1"),
    ("00x01011", "1"), ("00z01011", "1"), ("11111010", "0"), ("11111111", "1"),
    ("11111111", "x"), ("11111111", "z"),
]
# Xcelium 24.03-s004. Recheck the recorded traces when xrun is available.
ROWS = {
    4: "0000xxxx 00000000 00001010 00001111 00001011 00001011 00001011 00001111 00001111 00001111",
    6: "00xxxxxx 00100000 00011010 00001111 00x01011 00z01011 00z01011 00111111 00111111 00111111",
}


def fixture(work, top, field, packed):
    root = "s[0]" if packed else "s"
    src = work / (top + ".sv")
    src.write_text(f"""package p;
  localparam int N = 2;
  typedef logic [1:0] unit_t;
endpackage
module {top} #(parameter int unsigned N = 2)
  (input logic [7:0] a, input logic idx, output logic [7:0] y);
  typedef logic [1:0] unit_t;
  typedef logic [2*N-1:0] word_t;
  struct {'packed ' if packed else ''}{{logic valid; {field} lo;}} s{' [0:1]' if packed else ''};
  always_latch if (idx) {root}.lo = a;
  assign y = {root}.lo;
endmodule
""")
    return src


def simulate(work, src, expected):
    drives = [f"""    {{a,idx}} = 9'b{a}{idx}; #1 $display("ROW %b %b", y2, y3);"""
              for a, idx in PAIRS]
    (work / "tb.sv").write_text(f"""module tb;
  logic [7:0] a;
  logic idx;
  wire [7:0] y2, y3;
  {src.stem} #(.N(2)) d2(a, idx, y2);
  {src.stem} #(.N(3)) d3(a, idx, y3);
  initial begin
""" + "\n".join(drives) + """
    $finish;
  end
endmodule
""")
    result = subprocess.run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                             src.name, "tb.sv"], cwd=work, check=True, text=True,
                            stdout=subprocess.PIPE, timeout=60)
    got = [line.split()[1:] for line in result.stdout.splitlines() if line.startswith("ROW ")]
    if got != [list(pair) for pair in zip(*expected)]:
        raise SystemExit(f"{src.stem} unexpected simulator trace {got}")


def check(directory):
    cases = directory / "cases.json"
    stimuli = [dict(a=a, idx=idx) for a, idx in PAIRS]
    plans, requests, traces = [], [], []
    live = shutil.which("xrun")
    if live:
        subprocess.run(["xrun", "-version"], cwd=directory, check=True)
    else:
        print("Using recorded Xcelium rows. Icarus 13 lacks unpacked struct support.")
    for i, (field, packed, widths) in enumerate(FIELDS):
        top = f"member{i}"
        work = directory / top
        work.mkdir()
        src = fixture(work, top, field, packed)
        envelope = str(src) + ".json"
        extract.process_symbolic(top, [str(src)], [], envelope, allow_errors=False,
                                 retain_proc_rewrites=True)
        for n, width in zip((2, 3), widths):
            name = f"{top}_{n}"
            plans.append(dict(name=name, params={"N": n}, signals=["y"], stimulus=stimuli))
            requests.append(f"{envelope}\t{cases}\t{name}\tsrc\n")
            traces.append(ROWS[width].split())
        if live:
            simulate(work, src, traces[-2:])

    cases.write_text(json.dumps({"cases": plans}))
    run = subprocess.run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                          "--server"], input="".join(requests), capture_output=True,
                         check=True, text=True, timeout=120)
    records = [r for r in run.stderr.split("\n") if r.startswith("SVBATCH-RECORD ")]
    if len(records) != len(plans):
        raise SystemExit(run.stderr)
    for plan, expected, record in zip(plans, traces, records):
        status, payload = record.split("\t", 1)
        got = [r for r in payload.split("\x1f") if r.startswith("CYCLE ")]
        if status != "SVBATCH-RECORD 0" or got != [f"CYCLE {i} y={v}" for i, v in enumerate(expected)]:
            raise SystemExit(f"{plan['name']} expected {expected}, got {record}")
        print(plan["name"], "MATCH", len(got))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        check(Path(td).resolve())
