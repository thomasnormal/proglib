#!/usr/bin/env python3
"""Receipt for the process-property containment boundary."""

import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "process_status_refuse.sv"


def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def extract(source, top):
    out = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
    out.close()
    run(["python3", "extractors/sv/extract.py", "--top", top,
         "-o", out.name, str(source)])
    return json.load(open(out.name, encoding="utf-8"))


def first_statement(envelope):
    return envelope["design"]["modules"][0]["processes"][0]["body"]["stmts"][0]


def main():
    status = extract(SOURCE, "process_status_refuse")
    node = status["design"]["modules"][0]["processes"][0]["body"]["stmts"][1]
    assert node["value"]["operand"]["sv_kind"] == "ClassProperty:process::status"

    methods = {
        "kill": "p.kill();",
        "await": "p.await();",
        "suspend": "p.suspend();",
        "resume": "p.resume();",
    }
    for name, statement in methods.items():
        source = ("module process_member(output logic q); process p; "
                  "initial begin " + statement + " q = 1'b0; end endmodule\n")
        with tempfile.NamedTemporaryFile(mode="w", suffix=".sv", delete=False) as f:
            f.write(source)
            path = Path(f.name)
        envelope = extract(path, "process_member")
        assert first_statement(envelope)["sv_kind"] == f"ClassProperty:process::{name}"

    print("ordinary extractor: process::status is a named refusal")
    print("ordinary extractor: kill/await/suspend/resume are named refusals")
    print("scope: IEEE 1800-2023 §18.6 process identity and scheduling")


if __name__ == "__main__":
    main()
