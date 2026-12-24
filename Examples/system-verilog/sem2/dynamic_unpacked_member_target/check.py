#!/usr/bin/env python3
"""Xcelium rows for dynamic fixed-unpacked packed-member targets."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "dynamic_unpacked_member_target.sv"
ENVELOPE = HERE / "dynamic_unpacked_member_target.sv.json"

TB = r'''module tb;
  logic clk;
  integer index, nba_index;
  logic [1:0] source, nba_source;
  logic [1:0] off0, off1, gen0, gen1, nba0, nba1;
  dynamic_unpacked_member_target dut(
    .clk(clk), .index(index), .source(source),
    .nba_index(nba_index), .nba_source(nba_source),
    .off0(off0), .off1(off1), .gen0(gen0), .gen1(gen1),
    .nba0(nba0), .nba1(nba1));
  task row(input [8*8-1:0] label);
    nba_index = index;
    #1 clk = 1; #1 clk = 0; #1
    $display("ROW %0s index=%0d off=%b%b gen=%b%b nba=%b%b",
               label, index, off1, off0, gen1, gen0, nba1, nba0);
  endtask
  initial begin
    clk = 0;
    source = 2'b10;
    nba_source = 2'b10;
    index = -2; row("low2");
    index = -1; row("in0");
    index = 0; row("in1");
    index = 1; row("high");
    index = 2; row("high2");
    index = 32'hxxxxxxxx; row("x");
    $finish;
  end
endmodule
'''

EXPECTED = [
    "ROW low2 index=-2 off=0000 gen=0000 nba=0000",
    "ROW in0 index=-1 off=0010 gen=0000 nba=0010",
    "ROW in1 index=0 off=1000 gen=0010 nba=1000",
    "ROW high index=1 off=0000 gen=1000 nba=0000",
    "ROW high2 index=2 off=0000 gen=0000 nba=0000",
    "ROW x index=x off=0000 gen=0000 nba=0000",
]


def main():
    expected_envelope = ENVELOPE.read_bytes()
    with tempfile.NamedTemporaryFile(suffix=".json") as retained:
        subprocess.run(["python3", "extractors/sv/extract.py", "--top",
                        "dynamic_unpacked_member_target",
                        "--retain-proc-rewrites", "-o", retained.name,
                        str(SOURCE)],
                       cwd=HERE.parents[3], check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        retained_data = json.loads(Path(retained.name).read_text())
    retained_targets = []
    def walk(node):
        if isinstance(node, dict):
            if node.get("kind") in ("BlockingAssign", "NonblockingAssign"):
                target = node.get("target", {})
                if (target.get("kind") == "ArraySel"
                        and target.get("part") is not None):
                    retained_targets.append((node["kind"], target))
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)
    walk(retained_data)
    def has_member(kind, name, rhs_kind):
        return any(
            assignment_kind == kind and target.get("name") == name
            and target.get("indices", [{}])[0].get("op") == "+"
            and target["indices"][0].get("right", {}).get("kind") == rhs_kind
            and target["part"]["left"].get("value") == 1
            and target["part"]["right"].get("value") == 0
            for assignment_kind, target in retained_targets)
    if not has_member("BlockingAssign", "off_value", "ParamRef"):
        raise SystemExit("retained parameter member target missing")
    if not has_member("BlockingAssign", "gen_value", "GenvarRef"):
        raise SystemExit("retained genvar member target missing")
    if not has_member("NonblockingAssign", "nba_value", "ParamRef"):
        raise SystemExit("retained nonblocking member target missing")
    subprocess.run(["python3", "extractors/sv/extract.py", "--top",
                    "dynamic_unpacked_member_target", str(SOURCE)],
                   cwd=HERE.parents[3], check=True,
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if ENVELOPE.read_bytes() != expected_envelope:
        raise SystemExit("committed envelope is stale")
    if shutil.which("xrun") is None:
        print("Xcelium 24.03-s004: unavailable; no oracle result claimed")
        return
    with tempfile.TemporaryDirectory(prefix="sv-dynamic-member-", dir="/dev/shm") as td:
        work = Path(td)
        tb = work / "tb.sv"
        tb.write_text(TB)
        result = subprocess.run(
            ["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
             str(SOURCE), str(tb)], cwd=work, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    rows = [line for line in result.stdout.splitlines() if line.startswith("ROW ")]
    if rows != EXPECTED:
        raise SystemExit(f"Xcelium rows mismatch: {rows!r} != {EXPECTED!r}")
    print("Xcelium 24.03-s004: 6 rows MATCH")


if __name__ == "__main__":
    main()
