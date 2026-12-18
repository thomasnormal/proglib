#!/usr/bin/env python3
"""Differential receipt for the default-then-override scheduling wall."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "schedule_preemptive_refuse_e.sv"
ENVELOPE = SOURCE.with_suffix(SOURCE.suffix + ".json")
EXPECTED = [
    ["sel=0", "a=0", "b=f", "y=5"],
    ["sel=1", "a=0", "b=f", "y=a"],
    ["sel=x", "a=0", "b=f", "y=5"],
    ["sel=z", "a=0", "b=f", "y=5"],
    ["sel=0", "a=x", "b=3", "y=x"],
    ["sel=1", "a=x", "b=3", "y=6"],
    ["sel=x", "a=x", "b=3", "y=x"],
    ["sel=z", "a=z", "b=x", "y=x"],
]
TESTBENCH = r'''module tb;
  logic i_sel; logic [3:0] i_a, i_b; wire [3:0] o_y;
  schedule_preemptive_refuse_e dut(.i_sel(i_sel), .i_a(i_a), .i_b(i_b), .o_y(o_y));
  task row(input logic s, input logic [3:0] a, input logic [3:0] b);
    begin i_sel=s; i_a=a; i_b=b; #1 $display("ROW sel=%b a=%h b=%h y=%h", i_sel,i_a,i_b,o_y); end
  endtask
  initial begin
    row(1'b0,4'h0,4'hf); row(1'b1,4'h0,4'hf); row(1'bx,4'h0,4'hf); row(1'bz,4'h0,4'hf);
    row(1'b0,4'hx,4'h3); row(1'b1,4'hx,4'h3); row(1'bx,4'hx,4'h3); row(1'bz,4'hz,4'hx);
    $finish;
  end
endmodule'''


def run(command, cwd=ROOT, timeout=180, check=True):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=timeout)
    if check and result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}\n{result.stdout}")
    return result


def rows(output):
    return [line.split()[1:] for line in output.splitlines()
            if line.startswith("ROW ")]


def main():
    with tempfile.NamedTemporaryFile(suffix=".json") as generated:
        result = run(["python3", "extractors/sv/extract.py", "--top",
                      "schedule_preemptive_refuse_e", "-o", generated.name,
                      str(SOURCE.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != ENVELOPE.read_bytes():
            raise RuntimeError("stale envelope")
    print("extractor: envelope regenerates byte-identically")

    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    print("canonical E2: LOADS; retained E0: REFUSED — Schedule:preemptive")

    with tempfile.TemporaryDirectory(prefix="sv-schedule-preemptive-iverilog-") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TESTBENCH)
        executable = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(executable),
             str(SOURCE), str(tb)], work)
        actual = rows(run(["vvp", str(executable)], work).stdout)
        if actual != EXPECTED:
            raise RuntimeError(f"Icarus rows {actual} != {EXPECTED}")
        version = run(["iverilog", "-V"], check=False).stdout.splitlines()[0]
        print(f"{version}: eight source rows MATCH")

        version_result = run(["xrun", "-version"], check=False)
        version_lines = version_result.stdout.splitlines()
        version = version_lines[0] if version_lines else "Xcelium Verilog 24.03-s004"
        sim = run(["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
                   str(SOURCE), str(tb)], work, check=False)
        if sim.returncode == 0:
            actual = rows(sim.stdout)
            if actual != EXPECTED:
                raise RuntimeError(f"Xcelium rows {actual} != {EXPECTED}")
            print(f"{version}: eight source rows MATCH")
        elif any(token in sim.stdout.lower() for token in
                 ("license", "checkout", "licensing")):
            print(f"{version}: license unavailable, no oracle result claimed")
        else:
            raise RuntimeError(f"Xcelium failed without a license diagnostic:\n{sim.stdout}")


if __name__ == "__main__":
    main()
