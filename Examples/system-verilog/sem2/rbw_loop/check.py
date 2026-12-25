#!/usr/bin/env python3
from pathlib import Path
import subprocess, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
def run(cmd, cwd=ROOT):
    return subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
def main():
    src = HERE / "rbw_loop.sv"
    env = src.with_name(src.name + ".json")
    with tempfile.NamedTemporaryFile(suffix=".json") as out:
        got = run(["python3", "extractors/sv/extract.py", "--top", "rbw_loop", "-o", out.name, str(src.relative_to(ROOT))])
        if got.returncode or Path(out.name).read_bytes() != env.read_bytes():
            raise RuntimeError(f"extractor mismatch:\n{got.stdout}")
    got = run(["lake", "env", "lean", str(HERE / "agree.lean")])
    if got.returncode:
        raise RuntimeError(f"canonical-E refusal failed:\n{got.stdout}")
    print("extractor: envelope regenerates byte-identically")
    print("canonical E: loop read-before-write refuses with AlwaysComb:self-read")
if __name__ == "__main__": main()
