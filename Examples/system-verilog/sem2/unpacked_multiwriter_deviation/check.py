#!/usr/bin/env python3
"""Neutral regression for the named unpacked multi-writer deviation."""
import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EXTRACT = ROOT / "extractors/sv/extract.py"

def run(top, source, expect_ok):
    with tempfile.NamedTemporaryFile(suffix=".json") as out:
        p = subprocess.run(["python3", str(EXTRACT), "--top", top, "-o", out.name,
                            str(source)], cwd=ROOT, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bool(p.returncode == 0) != expect_ok:
            raise RuntimeError(f"{source.name}: rc={p.returncode}\n{p.stdout}")
        if expect_ok:
            module = json.loads(Path(out.name).read_text())["design"]["modules"][0]
            assert module["deviations"] == [
                "always_ff-multi-writer-unpacked-indexed-composite"]
            assert not any("SlangAnalysis:" in x.get("sv_kind", "")
                           for x in module["others"])
            print("positive: named deviation retained, analysis node absent")
        else:
            assert "MultipleAlwaysAssigns" in p.stdout
            print(f"negative: {source.name} remains refused")

run("unpacked_multiwriter_deviation", HERE / "unpacked_multiwriter_deviation.sv", True)
run("scalar_multiwriter_refuse", HERE / "scalar_multiwriter_refuse.sv", False)
run("packed_multiwriter_refuse", HERE / "packed_multiwriter_refuse.sv", False)
