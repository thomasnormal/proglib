#!/usr/bin/env python3
"""IEEE 1800-2023 §§9.2.2.2.1, 9.2.2.3, 10.4.1. Run from the repository root."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("extractors/sv").resolve()))
import extract

# Each pair is driven in one action. Include closed holds and x/z on both inputs.
PAIRS = "00 01 11 01 10 11 x1 z1 11 1x 1z".split()
OLD = "xx01101xzzz"
NEW = "x01001xz111"
# A one-bit projection of the two array fields keeps exactly the same
# stimulus and old/new value checks for scalar and array controls.
STRUCT = "struct {logic p; logic q;} s;"
PACKED = "struct packed {logic p; logic q;} s;"
ARRAY = "typedef struct packed {logic p; logic q;} word_t; word_t s [0:1];"
# name, declaration, enabled statements, simulator rows
CASES = [
    ("agg00", STRUCT, "s.p = a; y = s.q; s.q = a;", OLD),
    ("agg01", PACKED, "s.p = a; y = s.q; s.q = a;", OLD),
    ("agg02", STRUCT, "s.p = a; s.q = a; y = s.q;", NEW),
    ("agg03", PACKED, "s.p = a; s.q = a; y = s.q;", NEW),
    ("agg05", ARRAY, "s[0].q = a; y = s[0].q;", NEW),
    ("agg06", ARRAY, "s[0].p = a; y = s[0].q; s[0].q = a;", OLD),
    ("agg07", ARRAY, "s[1].q = a; y = s[0].q; s[0].q = a;", OLD),
    ("agg08", ARRAY, "y = s[0].q; s[0].q = a;", OLD),
    ("agg09", ARRAY, "s[0].p = a; s[0].q = a; y = s[0].p;", NEW),
]

# Static block locals keep their value between activations (§6.21).
# Reading an aggregate can cause the settling pass to revisit the body.
# The declaration itself cannot supply the prior bit on any path.
LOCAL = "logic [1:0] prior; s.q = a; "
CASES.extend([
    ("local_old", STRUCT, LOCAL + "y = prior[0]; prior[0] = s.q;", OLD),
    ("local_other", STRUCT, LOCAL + "prior[1] = a; y = prior[0]; prior[0] = s.q;", OLD),
    ("local_same", STRUCT, LOCAL + "prior[0] = s.q; y = prior[0]; prior[1] = a;", NEW),
    ("local_join", STRUCT, LOCAL + "if (a) prior[0] = a; else prior[0] = s.q; y = prior[0];", NEW),
    ("local_packed", PACKED, LOCAL + "prior[1] = a; y = prior[0]; prior[0] = s.q;", OLD),
    ("local_packed_same", PACKED, LOCAL + "prior[0] = s.q; y = prior[0]; prior[1] = a;", NEW),
])

# A statement count must not hide a late sibling write. Exercise both
# sides of the old cutoff and a longer block, in both assignment orders.
for length in (251, 252, 257):
    prefix = "s.p = a;\n    " * length
    CASES.extend([
        (f"late{length}", STRUCT, prefix + "y = s.q; s.q = a;", OLD),
        (f"safe{length}", STRUCT, prefix + "s.q = a; y = s.q;", NEW),
    ])

# A late case item and the last iteration have to participate as well.
ITEMS = "\n    ".join(f"9'd{i}: s.p=a;" for i in range(256))
LOOP = "for (int i=0; i<257; i++) s[i].q=a;"
LONG_ARRAY = "struct packed {logic p; logic q;} s [0:256];"
for name, tail, trace in [
    ("manyitem", "y=s.q; s.q=a;", OLD),
    ("safeitem", "s.q=a; y=s.q;", NEW),
]:
    statements = (f"case ({{8'd128,idx}})\n    {ITEMS}\n"
                  f"    9'd256, 9'd257: begin s.p=a; {tail} end default: s.p=a; endcase")
    CASES.append((name, STRUCT, statements, trace))
CASES.extend([
    ("manyiter", LONG_ARRAY, "s[0].p=a; y=s[256].q; " + LOOP, OLD),
    ("safeiter", LONG_ARRAY, "s[0].p=a; " + LOOP + " y=s[256].q;", NEW),
])

# Xcelium 24.03-s004 and 26.09. Each input token has eight data bits
# followed by the enable. The dynamic case writes through k, then changes k
# before the read. The conditional cases differ in which arms write s.lo.
INDEX = "000011110 111100001 010110101 110001011 xxxxxxx01 zzzzzzz11 zx01x10z0 010110111".split()
BRANCH = "000011110 111100001 010110101 101001011 1xxxxxx01 0zzzzzz11 zx01x10z0 010110101".split()
WIDE = "struct {logic [3:0] hi; logic [3:0] lo;} s;"
CELLS = "struct packed {logic [3:0] hi; logic [3:0] lo;} s [0:1]; logic k;"
PATHS = [
    ("dynamic00", CELLS, "k=a[7]; s[k].lo=a[3:0]; y=s[k].lo;",
     "xxxx 0000 1010 0101 xxxx xxxx xxxx 1011".split()),
    ("dynamic01", CELLS, "k=a[7]; s[k].lo=a[3:0]; k=~k; y=s[k].lo; s[k].lo=a[3:0];",
     "xxxx xxxx 0000 1010 xxxx xxxx xxxx 0101".split()),
    ("then_only", WIDE, "if(a[7]) s.lo=a[3:0]; else s.hi=a[7:4]; y=s.lo; s.lo=a[3:0];",
     "xxxx 0000 0000 0101 xxx0 xxx0 xxx0 zzz1".split()),
    ("else_only", WIDE, "if(a[7]) s.hi=a[7:4]; else s.lo=a[3:0]; y=s.lo; s.lo=a[3:0];",
     "xxxx xxxx 1010 1010 0101 zzz1 zzz1 1010".split()),
    ("both_arms", WIDE, "if(a[7]) s.lo=a[3:0]; else s.lo=a[7:4]; y=s.lo;",
     "xxxx 0000 0101 0101 xxx0 0zzz 0zzz 0101".split()),
]
REFUSE = {
    "local_old", "local_other",
    "agg00", "agg06", "agg07", "agg08", "dynamic01", "then_only", "else_only",
    "late251", "late252", "late257", "manyitem", "manyiter",
}


def inputs(declaration):
    if declaration == CELLS:
        return INDEX
    if declaration == WIDE:
        return BRANCH
    return PAIRS


def fixture(directory, name, declaration, statements):
    pairs = inputs(declaration)
    wide = declaration in (CELLS, WIDE)
    ports = "input logic [7:0] a, input logic idx, output logic [3:0] y" if wide else (
        "input logic a, idx, output logic y")
    wires = "logic [7:0] a; logic idx; wire [3:0] y;" if wide else "logic a, idx; wire y;"
    src = directory / (name + ".sv")
    src.write_text(f"""module {name}({ports});
  {declaration}
  always_latch if (idx) begin
    {statements}
  end
endmodule
""")
    tb = directory / "tb.sv"
    drives = [f"""    {{a,idx}} = {len(pair)}'b{pair}; #1 $display("ROW %b", y);""" for pair in pairs]
    tb.write_text(f"""module tb;
  {wires}
  {name} dut(a, idx, y);
  initial begin
""" + "\n".join(drives) + """
    $finish;
  end
endmodule
""")
    return src


def simulate(src, packed, expected):
    def run(*cmd):
        return subprocess.run(cmd, cwd=src.parent, text=True, stdout=subprocess.PIPE,
                              check=True, timeout=60).stdout

    def compare(tool, output):
        rows = [line[4:] for line in output.splitlines() if line.startswith("ROW ")]
        if rows != list(expected):
            raise SystemExit(f"{src.stem} {tool} got {rows}, expected {expected}")
        print(src.stem, tool, " ".join(rows))

    if packed:  # Icarus 13 cannot elaborate unpacked structs.
        run("iverilog", "-g2012", "-s", "tb", "-o", "sim", src.name, "tb.sv")
        compare("Icarus", run("vvp", "sim"))
    if shutil.which("xrun"):
        compare("Xcelium", run("xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                                "-top", "tb", src.name, "tb.sv"))


def check(directory):
    plans = []
    cases = directory / "cases.json"
    requests = []
    for name, declaration, statements, expected in CASES + PATHS:
        stimulus = [dict(a=pair[:-1], idx=pair[-1]) for pair in inputs(declaration)]
        if len(stimulus) != len(expected):
            raise ValueError(f"{name} incomplete trace")
        plans.append(dict(name=name, signals=["y"], stimulus=stimulus))
        work = directory / name
        work.mkdir()
        src = fixture(work, name, declaration, statements)
        simulate(src, declaration == PACKED, expected)
        envelope = str(src) + ".json"
        extract.process_symbolic(name, [str(src)], [], envelope, allow_errors=False,
                                 retain_proc_rewrites=True)
        requests.append(f"{envelope}\t{cases}\t{name}\tsrc\n")

    cases.write_text(json.dumps({"cases": plans}))
    result = subprocess.run(["lake", "env", "lean", "--run", "harness/sv/runner_ecanon.lean",
                             "--server"], input="".join(requests), text=True, capture_output=True,
                            check=True, timeout=120)
    records = [r for r in result.stderr.split("\n") if r.startswith("SVBATCH-RECORD ")]
    if len(records) != len(plans):
        raise SystemExit(result.stderr)
    for (name, declaration, _, expected), record in zip(CASES + PATHS, records):
        status, payload = record.split("\t", 1)
        rows = [r for r in payload.split("\x1f") if r.startswith("CYCLE ")]
        if name in REFUSE:
            signal = "prior" if name in {"local_old", "local_other"} else "s"
            if (status != "SVBATCH-RECORD 1" or rows or f"reads '{signal}'" not in payload or
                    not payload.startswith("ERROR: instantiateE2: AlwaysLatch:self-read:")):
                raise SystemExit(f"{name} expected named refusal, got {record}")
            print(name, payload)
        elif name == "dynamic00":
            # The first four selections are known. With x on k the existing
            # runtime index refusal still applies, before any further value.
            if (status != "SVBATCH-RECORD 1" or rows != [
                    f"CYCLE {i} y={v}" for i, v in enumerate(expected[:4])]
                    or "MemberAccessExpression:aggregate: unknown index" not in payload):
                raise SystemExit(f"{name} expected four cycles then unknown index, got {record}")
            print(name, "canonical E", rows, "then unknown index")
        else:
            if status != "SVBATCH-RECORD 0" or rows != [
                    f"CYCLE {i} y={v}" for i, v in enumerate(expected)]:
                raise SystemExit(f"{name} expected {expected}, got {record}")
            print(name, "canonical E", expected)


if __name__ == "__main__":
    print(subprocess.getoutput("iverilog -V").splitlines()[0])
    if shutil.which("xrun"):
        subprocess.run(["xrun", "-version"], check=True)
    else:
        print("Xcelium unavailable, no live unpacked simulator result")
    with tempfile.TemporaryDirectory() as td:
        check(Path(td).resolve())
