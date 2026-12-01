"""Differential rows for typed unsigned bounds at safe allocation points."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).parent
SOURCE = HERE / "unsigned_bound_types.sv"
PARAMS = [None, ("IU", 0), ("IU", 1), ("BP", 0), ("BP", 1),
          ("LP", 0), ("LP", 1), ("LU", 0), ("LU", 1), ("BU", 0),
          ("BU", 1)]
NAMES = ("y_iu", "y_bp", "y_lp", "y_lu", "y_bu")


def run_row(tool, point, work):
    override = "" if point is None else f"#(.{point[0]}({point[1]}))"
    tb = work / "tb.sv"
    tb.write_text(
        "module tb;\n"
        f"  unsigned_bound_types {override} dut ();\n"
        "  initial begin\n"
        "    #1; $display(\"WIDTHS %0d %0d %0d %0d %0d SIZES %0d %0d %0d %0d %0d\",\n"
        "      $bits(dut.y_iu), $bits(dut.y_bp), $bits(dut.y_lp),\n"
        "      $bits(dut.y_lu), $bits(dut.y_bu), $size(dut.mem_iu),\n"
        "      $size(dut.mem_bp), $size(dut.mem_lp), $size(dut.mem_lu),\n"
        "      $size(dut.mem_bu));\n"
        "  end\n"
        "endmodule\n"
    )
    if tool == "iverilog":
        exe = work / "a.out"
        subprocess.run(
            ["iverilog", "-g2012", "-s", "tb", "-o", str(exe),
             str(SOURCE), str(tb)], check=True, cwd=work,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        output = subprocess.run(["vvp", str(exe)], check=True, cwd=work,
                                stdout=subprocess.PIPE, text=True).stdout
    else:
        output = subprocess.run(
            ["xrun", "-sv", "-q", "-timescale", "1ns/1ps", "-top", "tb",
             str(SOURCE), str(tb)], check=True, cwd=work,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            timeout=60,
        ).stdout
    match = re.search(r"WIDTHS ([0-9 ]+) SIZES ([0-9 ]+)", output)
    if not match:
        raise AssertionError(f"{tool} produced no WIDTHS row for {point!r}:\n{output}")
    return tuple(map(int, match.group(1).split())), tuple(map(int, match.group(2).split()))


def main():
    tools = ["iverilog"]
    if shutil.which("xrun"):
        tools.append("xrun")
    expected = {
        None: 4,
        ("IU", 0): 1, ("IU", 1): 2,
        ("BP", 0): 1, ("BP", 1): 2,
        ("LP", 0): 1, ("LP", 1): 2,
        ("LU", 0): 1, ("LU", 1): 2,
        ("BU", 0): 1, ("BU", 1): 2,
    }
    for tool in tools:
        with tempfile.TemporaryDirectory(prefix="sv-unsigned-bound-") as temp:
            work = Path(temp)
            for point in PARAMS:
                widths, sizes = run_row(tool, point, work)
                want = expected[point]
                index = {"IU": 0, "BP": 1, "LP": 2, "LU": 3, "BU": 4}
                expected_row = [4] * 5
                expected_sizes = [4] * 5
                if point is not None:
                    expected_row[index[point[0]]] = want
                    expected_sizes[index[point[0]]] = want
                assert widths == tuple(expected_row), (tool, point, widths)
                assert sizes == tuple(expected_sizes), (tool, point, sizes)
        version = subprocess.run([tool, "-V" if tool == "iverilog" else "-version"],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, check=False).stdout.splitlines()[0]
        print(f"{tool} {version}: {len(PARAMS)} typed-bound rows MATCH")


if __name__ == "__main__":
    main()
