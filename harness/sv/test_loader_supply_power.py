#!/usr/bin/env python3
"""Focused extractor regression rows for supply nets and undriven power pins."""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
POSITIVE = [
    ("supply_net_fixture", ROOT / "Examples/system-verilog/sem2/loader_gates_nets_family/supply_net_fixture.sv"),
    ("supply_to_child_fixture", ROOT / "Examples/system-verilog/sem2/loader_gates_nets_family/supply_to_child_fixture.sv"),
    ("power_pins_fixture", ROOT / "Examples/system-verilog/sem2/loader_ports_family/power_pins_fixture.sv"),
]


def extract(top, source, out):
    return subprocess.run(
        ["python3", "extractors/sv/extract.py", "--top", top, str(source), "-o", str(out), "--census"],
        cwd=ROOT, text=True, capture_output=True, check=False,
    )


def refusal_kinds(doc):
    out = []
    def walk(x):
        if isinstance(x, dict):
            if x.get("kind") == "Unsupported":
                out.append(x.get("sv_kind"))
            for v in x.values():
                walk(v)
        elif isinstance(x, list):
            for v in x:
                walk(v)
    walk(doc)
    return out


def main():
    with tempfile.TemporaryDirectory(prefix="sv-supply-power-", dir="/dev/shm") as td:
        for top, source in POSITIVE:
            out = Path(td) / (top + ".json")
            p = extract(top, source, out)
            if p.returncode != 0:
                raise SystemExit(f"{top}: extractor failed\n{p.stderr}")
            doc = json.loads(out.read_text())
            kinds = refusal_kinds(doc)
            if kinds:
                raise SystemExit(f"{top}: positive fixture refused {kinds}")
            if top == "power_pins_fixture":
                child = next(m for m in doc["design"]["modules"] if m["name"] == "power_pins_cell")
                if [p["dir"] for p in child["ports"]] != ["in", "out", "in", "in"]:
                    raise SystemExit("undriven child inout was not lowered to input-only ports")

        bad_supply = ROOT / "Examples/system-verilog/sem2/loader_gates_nets_family/supply0_fixture.sv"
        bad = Path(td) / "supply0_bad.json"
        p = extract("supply0_fixture", bad_supply, bad)
        if p.returncode != 0 or "NetSymbol:Supply0" not in p.stdout:
            raise SystemExit("supply0 second-driver refusal changed")

        bad_inout = ROOT / "Examples/system-verilog/sem2/inout_wall/inout_wall.sv"
        bad = Path(td) / "inout_bad.json"
        p = extract("inout_repro", bad_inout, bad)
        if p.returncode != 0:
            raise SystemExit("child-driven inout refusal changed")
        doc = json.loads(bad.read_text())
        top = next(m for m in doc["design"]["modules"] if m["name"] == "inout_repro")
        pad = next(p for p in top["ports"] if p["name"] == "pad")
        conn = next(p for p in top["generates"][0]["ports"] if p["port"] == "pad")
        if pad.get("dir") != "inout" or conn.get("dir") != "inout":
            raise SystemExit("child-driven inout was silently lowered to input")
    print("supply/power focused rows: PASS")


if __name__ == "__main__":
    main()
