import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

/-!
Canonical-E receipt for IEEE 1800-2023 §§7.4.6 and 11.5.1. The source-shaped
nested generated select is retained in the envelope. The width-four instance
hits the current resize boundary, while width eight remains executable.
-/
namespace Examples.«system-verilog».sem2.generated_array_nested_canonical_e
open LeanModels.Sv LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 generatedArrayNestedCanonicalE from
  "Examples/system-verilog/sem2/generated_array_nested_canonical_e/generated_array_nested_canonical_e.sv.json"

def refusal : String := "Resize:target-narrower-than-expression"

def stimuli8 : List SvState := [
  [],
  [("x", LVec.ofNat 8 0), ("taps", LVec.ofNat 8 0)],
  [("x", LVec.ofNat 8 0xa5), ("taps", LVec.ofNat 8 0x3c)],
  [("x", LVec.lit "xxxxxxxx"), ("taps", LVec.ofNat 8 1)],
  [("x", LVec.ofNat 8 0x12), ("taps", LVec.lit "xxxxxxxx")],
  [("x", LVec.lit "zzzzzzzz"), ("taps", LVec.ofNat 8 3)],
  [("x", LVec.ofNat 8 0x81), ("taps", LVec.lit "zzzzzzzz")],
  [("x", LVec.ofNat 8 0xff), ("taps", LVec.ofNat 8 1)]]

def outputs8 : Res (List String) := do
  let d ← generatedArrayNestedCanonicalE.e 8
  let rows ← runCoreMemRows d d.initial stimuli8
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard match generatedArrayNestedCanonicalE.e 4 with
  | .unsupported msg => msg == refusal
  | .ok _ | .timeout => false
#guard match outputs8 with
  | .ok ["xxxxxxxx", "00000000", "01111101", "xxxxxxxx", "xxxxxx10",
      "xxxxxxxz", "xxxxxxx1", "01010101"] => true
  | _ => false

end Examples.«system-verilog».sem2.generated_array_nested_canonical_e
