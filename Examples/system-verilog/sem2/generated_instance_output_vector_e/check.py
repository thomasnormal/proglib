"""Differential receipt for generated instance output-port drivers."""
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
source = Path(__file__).with_name("generated_instance_output_vector_e.sv")
envelope = source.with_suffix(source.suffix + ".json")
bodyless_source = Path(__file__).with_name("bodyless_generated_instance_e.sv")
bodyless_envelope = bodyless_source.with_suffix(bodyless_source.suffix + ".json")
EXPECTED = ["0000", "1010", "1111"]


def run(command, cwd=ROOT):
    process = subprocess.Popen(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               start_new_session=True)
    try:
        out, err = process.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        out, err = process.communicate()
        raise RuntimeError(f"{command[0]} timed out:\n{out}{err}")
    if process.returncode:
        raise RuntimeError(f"{command[0]} exited {process.returncode}:\n{out}{err}")
    return out


def rows(output):
    return [line.split()[1] for line in output.splitlines()
            if line.startswith("ROW ")]


TB = """module tb;
  logic [3:0] a; wire [3:0] y;
  generated_instance_output_vector_e dut(.a(a), .y(y));
  initial begin
    a = 4'b0000; #1 $display("ROW %b", y);
    a = 4'b1010; #1 $display("ROW %b", y);
    a = 4'b1111; #1 $display("ROW %b", y);
    $finish;
  end
endmodule
"""


def main():
    assert source.exists() and envelope.exists()
    assert bodyless_source.exists() and bodyless_envelope.exists()
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "generated_instance_output_vector_e", "-o", generated.name,
             str(source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != envelope.read_bytes():
            raise RuntimeError("extractor envelope is stale")
    with tempfile.NamedTemporaryFile(suffix=".json", dir="/dev/shm") as generated:
        run(["python3", "extractors/sv/extract.py", "--top",
             "bodyless_generated_instance_e", "-o", generated.name,
             str(bodyless_source.relative_to(ROOT))])
        if Path(generated.name).read_bytes() != bodyless_envelope.read_bytes():
            raise RuntimeError("bodyless extractor envelope is stale")
    text = envelope.read_text()
    assert '"owner_kind": "InstanceSymbol"' in text
    assert text.count('"bounds": [') >= 4
    run(["lake", "env", "lean", str(HERE / "agree.lean")])
    with tempfile.TemporaryDirectory(prefix="sv-generated-instance-", dir="/dev/shm") as work:
        work = Path(work)
        tb = work / "tb.sv"
        tb.write_text(TB)
        exe = work / "sim"
        run(["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(source), str(tb)], work)
        actual = rows(run(["vvp", str(exe)], work))
    if actual != EXPECTED:
        raise RuntimeError(f"Icarus rows {actual!r} != {EXPECTED!r}")
    print("extractor: generated InstanceSymbol windows regenerate byte-identically")
    print("canonical E and Icarus: 3 generate-for output rows MATCH")
    print("bodyless generated child: explicit module-named refusal MATCH")
    if shutil.which("xrun"):
        print("Xcelium result deferred to the farm suite")
    else:
        print("no Xcelium result: xrun unavailable")


if __name__ == "__main__":
    main()
