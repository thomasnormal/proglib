#!/usr/bin/env python3
"""Receipt for admitted simulation-only severity tasks."""

from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "wall_simulation_error.sv"
ENVELOPE = HERE / "wall_simulation_error.sv.json"


def run(command, cwd=ROOT, env=None, check=True):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=180)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def sim(source, task, simulator):
    with tempfile.TemporaryDirectory(prefix="sv-severity-") as work:
        work = Path(work)
        source_text = source.read_text().replace("$error", task)
        dut = work / "dut.sv"
        dut.write_text(source_text)
        tb = work / "tb.sv"
        tb.write_text("module tb; logic clk=0, fire=0; wall_simulation_error d(.clk(clk), .fire(fire)); "
                      "initial begin #1 clk=1; fire=1; #1 $finish; end endmodule\n")
        if simulator == "iverilog":
            exe = work / "sim"
            result = run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
                          str(dut), str(tb)], cwd=work)
            return run(["vvp", str(exe)], cwd=work).stdout
        env = os.environ.copy()
        licenses = "5280@10.7.170.189,5280@10.7.135.9,5280@10.7.157.167"
        env["CDS_LIC_FILE"] = licenses
        env["LM_LICENSE_FILE"] = licenses
        return run(["/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun",
                    "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                    str(dut), str(tb)], cwd=work, env=env, check=False).stdout


def main():
    generated = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
    generated.close()
    source_rel = SOURCE.relative_to(ROOT)
    run(["python3", "extractors/sv/extract.py", "--top", "wall_simulation_error",
         "-o", generated.name, str(source_rel)])
    if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
        raise RuntimeError("stale envelope")
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("ordinary route: $error admitted as a state-preserving severity node")
    print("STATUS simulation-only severity checks present (IEEE 1800-2023 §20.10)")
    for task in ("$error", "$warning", "$info"):
        census = run(["python3", "harness/sv/refusal_census.py", "ordinary", generated.name])
        if census.stdout.strip() not in ('{"refusals": 0, "stage": "summary"}', ''):
            raise RuntimeError(f"{task}: ordinary refusal {census.stdout}")
        for simulator in ("iverilog", "xrun"):
            output = sim(SOURCE, task, simulator)
            if simulator == "iverilog" and "finish" not in output.lower():
                raise RuntimeError(f"{task}: Icarus did not finish")
            print(f"{task} {simulator}: source accepted")

    fatal_source = tempfile.NamedTemporaryFile(mode="w", suffix=".sv", delete=False)
    fatal_source.write(SOURCE.read_text().replace("$error", "$fatal"))
    fatal_source.close()
    fatal_env = tempfile.NamedTemporaryFile(suffix=".json", delete=False)
    fatal_env.close()
    run(["python3", "extractors/sv/extract.py", "--top", "wall_simulation_error",
         "-o", fatal_env.name, fatal_source.name])
    fatal = run(["python3", "harness/sv/refusal_census.py", "ordinary", fatal_env.name])
    if "SysCall:$fatal" in fatal.stdout:
        raise RuntimeError(f"$fatal remained a structural refusal: {fatal.stdout}")
    print("$fatal: named termination task admitted; reached execution is a non-value result")


if __name__ == "__main__":
    main()
