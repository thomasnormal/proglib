#!/usr/bin/env python3
"""Receipt for the named interface-member event-control refusal."""

from pathlib import Path
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "event_on_interface_member.sv"
ENVELOPE = HERE / "event_on_interface_member.sv.json"


def run(command, cwd=ROOT, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def find_unsupported(value):
    if isinstance(value, dict):
        if value.get("kind") == "Unsupported":
            yield value
        for child in value.values():
            yield from find_unsupported(child)
    elif isinstance(value, list):
        for child in value:
            yield from find_unsupported(child)


def rows(output):
    return [line.split()[0] for line in output.splitlines()
            if line.startswith("n=")]


def find_nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from find_nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from find_nodes(child)


def main():
    run(["python3", "extractors/sv/extract.py", str(SOURCE)])
    if ENVELOPE.read_bytes() != Path(str(SOURCE) + ".json").read_bytes():
        raise RuntimeError("envelope is not reproducible")
    envelope = json.loads(ENVELOPE.read_text())
    refusals = list(find_unsupported(envelope))
    matching = [r for r in refusals
                if r.get("sv_kind") == "SignalEventControl:clock"]
    if len(matching) != 1 or any(
            r.get("sv_kind") == "ExtractorInternal:KeyError" for r in refusals):
        raise RuntimeError(f"unexpected refusal rows: {refusals}")
    print("extractor: SignalEventControl:clock (no internal error)")

    # The conformance loader uses the symbolic extractor path.  Exercise that
    # path as well, since the historical KeyError escaped only after the
    # parser-native event had been converted to an intermediate refusal.
    with tempfile.TemporaryDirectory(prefix="sv-event-interface-symbolic-") as work:
        symbolic = Path(work) / "event_on_interface_member.json"
        run(["python3", "extractors/sv/extract.py", "--top", "m",
             "-o", str(symbolic), str(SOURCE)])
        symbolic_design = json.loads(symbolic.read_text())
    symbolic_processes = [node for node in find_nodes(symbolic_design)
                          if node.get("kind") == "AlwaysEvent"]
    if not any(
            event.get("signal") == "b.clk"
            for process in symbolic_processes
            for event in process.get("events", [])):
        raise RuntimeError("symbolic extractor lost the interface-member event")
    if any(node.get("sv_kind", "").startswith("ExtractorInternal:")
           for node in find_nodes(symbolic_design)):
        raise RuntimeError("symbolic extractor leaked an internal error")
    print("symbolic extractor: AlwaysEvent b.clk (no internal error)")

    with tempfile.TemporaryDirectory(prefix="sv-event-interface-") as work:
        work = Path(work)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "m", "-o", str(exe),
             str(SOURCE)], cwd=work)
        if rows(run(["vvp", str(exe)], cwd=work)) != ["n=1"]:
            raise RuntimeError("Icarus Verilog 13.0 row mismatch")
    print("Icarus Verilog 13.0: n=1")

    xrun = Path("/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun")
    if not xrun.exists():
        print("Xcelium 24.03-s004: no result (binary unavailable)")
        return
    env = os.environ.copy()
    licenses = "5280@10.7.170.189,5280@10.7.135.9,5280@10.7.157.167"
    env["CDS_LIC_FILE"] = licenses
    env["LM_LICENSE_FILE"] = licenses
    with tempfile.TemporaryDirectory(prefix="sv-event-interface-xcelium-") as work:
        output = run([str(xrun), "-sv", "-q", "-timescale", "1ns/1ps",
                      "-top", "m", str(SOURCE)], cwd=work, env=env)
    if rows(output) != ["n=1"]:
        raise RuntimeError("Xcelium 24.03-s004 row mismatch")
    print("Xcelium 24.03-s004: n=1")


if __name__ == "__main__":
    main()
