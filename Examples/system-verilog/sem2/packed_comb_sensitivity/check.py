"""IEEE 1800-2023 §§9.2.2.2.1, 11.5.1. Run from the repository root."""
import itertools
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

DESIGNS = ('explicit_comb.sv', 'packed_swap.sv', 'packed_block.sv', 'packed_direct.sv', 'packed_cont.sv', 'packed_whole.sv', 'packed_range.sv')

def oracle(work):
    def run(*cmd):
        return subprocess.run(cmd, check=True, timeout=60, cwd=work, text=True,
                              stdout=subprocess.PIPE).stdout

    def rows(log, icarus=False):
        result = [line.split()[1:] for line in log.splitlines() if line.startswith("ROW ")]
        assert [row[0] for row in result] == list(map("".join, itertools.product("01xz", repeat=3)))
        mismatches = 0
        for pins, *words in result:
            assert len(words) == 3 * len(DESIGNS)
            for i, name in enumerate(DESIGNS):
                actual = words[3*i:3*i+3]
                expected = [pins[-1:], pins[-2:], pins]
                # Icarus 13.0 leaves this whole read stale after a partial
                # write. Xcelium is the oracle for this case (§9.2.2.2.1).
                if icarus and name == "packed_whole.sv":
                    mismatches += sum(a != b for a, b in zip(actual, expected))
                else:
                    assert actual == expected, (name, pins, actual)
        if icarus:
            print("Icarus packed_whole disagreements with Xcelium expectation", mismatches)
        return result

    sources = [HERE / name for name in (*DESIGNS, "tb.sv")]
    print(run("iverilog", "-V").splitlines()[0])
    run("iverilog", "-g2012", "-s", "tb", "-o", "sim", *sources)
    rows(run("vvp", "sim"), icarus=True)
    print(run("xrun", "-version").splitlines()[0])
    values = rows(run("xrun", "-sv", "-q", "-timescale", "1ns/1ps",
                             "-top", "tb", *sources))
    print(len(values), "rows, three widths, seven designs")
    return values

def check(work):
    import sys
    paths = []
    for mode in ([], ["--retain-proc-rewrites"]):
        for name in DESIGNS:
            source = HERE / name
            path = work / f"{source.stem}-{len(mode)}.sv.json"
            subprocess.run([sys.executable, "extractors/sv/extract.py", "--top", source.stem,
                            *mode, "-o", path, source], check=True, timeout=60)
            paths.append(path)
    result = subprocess.run(["lake", "env", "lean", "--run", HERE / "Check.lean", *paths],
                            text=True, stdout=subprocess.PIPE, timeout=180)
    print(result.stdout)
    result.check_returncode()
    expected = [f"CHECK {p.stem} N={n} route={route} rows={4**n} errors=0"
                for _ in range(2) for p in map(Path, DESIGNS)
                for n in (1, 2, 3) for _cache in range(2) for route in ("false", "true")]
    if result.stdout.splitlines() != expected:
        raise SystemExit("packed element sensitivity check failed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        oracle(Path(d))
        check(Path(d))
