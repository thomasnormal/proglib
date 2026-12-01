#!/usr/bin/env python3
"""Bound the canonical-E scalar NBA commit regression.

The source-shaped 20-write edge is deliberately generated in a temporary
directory so this check exercises the approved extractor and ordinary loader
without adding a benchmark design to the semantic corpus.  The Lean probe
reports the evaluator-only time separately from Lean startup and compilation.
"""

from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
EVAL_LIMIT_MS = 1_000


def source() -> str:
    writes = "\n".join(f"      r{i} <= d[{i}];" for i in range(20))
    regs = " ".join(f"logic r{i};" for i in range(20))
    bits = ", ".join(f"r{i}" for i in reversed(range(20)))
    return f"""module nba_perf_w26(input logic clk, input logic [19:0] d,
  output logic [19:0] q);
  {regs}
  always_ff @(posedge clk) begin
{writes}
  end
  assign q = {{{bits}}};
endmodule
"""


def probe(envelope: Path) -> Path:
    return envelope.with_suffix(".lean")


def lean_probe(envelope: Path) -> str:
    return f'''import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 perf from "{envelope}"
def result : String :=
  match perf.e with
  | .ok E =>
      match E.initialState with
      | .ok s =>
          let rows := [[("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 20 678490)],
                       [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 20 678490)]]
          match runCoreMemRows E s rows with
          | .ok ss => String.intercalate "," (ss.map fun x =>
              SvState.showSignal (CoreMemState.view E x) "q")
          | .unsupported e => "unsupported:" ++ e
          | .timeout => "timeout"
      | .unsupported e => "initial unsupported:" ++ e
      | .timeout => "initial timeout"
  | .unsupported e => "instantiate unsupported:" ++ e
  | .timeout => "instantiate timeout"
#eval do
  let t ← IO.monoMsNow
  let x := result
  let u ← IO.monoMsNow
  pure (u - t, x)
'''


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="sv-perf-w26-") as temp:
        work = Path(temp)
        source_path = work / "nba_perf_w26.sv"
        envelope = work / "nba_perf_w26.sv.json"
        source_path.write_text(source(), encoding="utf-8")
        subprocess.run(
            ["python3", "extractors/sv/extract.py", str(source_path), "--top", "nba_perf_w26", "-o", str(envelope)],
            cwd=ROOT, check=True, timeout=30,
        )
        lean_path = probe(envelope)
        lean_path.write_text(lean_probe(envelope), encoding="utf-8")
        run = subprocess.run(
            ["lake", "env", "lean", str(lean_path)],
            cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=60,
        )
        match = re.search(r"\((\d+), \"([^\"]*)\"\)", run.stdout)
        if match is None:
            raise RuntimeError(f"missing benchmark result:\n{run.stdout}")
        elapsed = int(match.group(1))
        observed = match.group(2)
        expected = "xxxxxxxxxxxxxxxxxxxx,10100101101001011010"
        if elapsed > EVAL_LIMIT_MS:
            raise RuntimeError(f"canonical-E evaluator took {elapsed} ms, limit is {EVAL_LIMIT_MS} ms")
        if observed != expected:
            raise RuntimeError(f"canonical-E result {observed!r}, expected {expected!r}")
        print(f"canonical E: k=20 scalar NBAs, evaluator={elapsed} ms, result MATCH")


if __name__ == "__main__":
    main()
