#!/usr/bin/env python3
"""Differential receipt for the implicit-event re-trigger wall."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "implicit_event_retrigger.sv"
TB = HERE / "implicit_event_retrigger_tb.sv"
ICARUS_PIN = "s20250103-64-gdad78d525"
XCELIUM_PIN = "24.03-s004"
EXPECTED = ["a=0 y=0", "a=1 y=1"]


def run(command: list[str], cwd: Path) -> str:
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="implicit-event-retrigger-") as directory:
        work = Path(directory)
        iverilog_version = run(["iverilog", "-V"], work).splitlines()[0]
        xcelium_version = run(["xrun", "-version"], work).splitlines()[0]
        if ICARUS_PIN not in iverilog_version or XCELIUM_PIN not in xcelium_version:
            raise RuntimeError(f"unexpected simulator versions: {iverilog_version}; {xcelium_version}")
        run(["iverilog", "-g2012", "-s", "implicit_event_retrigger_tb", "-o", "sim", str(SOURCE), str(TB)], work)
        run(["xrun", "-elaborate", "-sv", "-q", "-top", "implicit_event_retrigger_tb", str(SOURCE), str(TB)], work)
        traces = [run(["vvp", "sim"], work), run(["xrun", "-R", "-q"], work)]
        rows = [[line for line in trace.splitlines() if line.startswith("a=")] for trace in traces]
        if rows != [EXPECTED, EXPECTED]:
            raise RuntimeError(f"simulators disagree or returned an unexpected trace: {rows}")
        print(iverilog_version)
        print(xcelium_version)
        print("Icarus/Xcelium agree on 2/2 rows: a=0 y=0; a=1 y=1")
        print("canonical E: exact runtime refusal at ProceduralBlockSymbol:Always")


if __name__ == "__main__":
    main()
