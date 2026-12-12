import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.generated_array_width_mismatch_refuse
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 generatedArrayWidthMismatchRefuse
  from "Examples/system-verilog/sem2/generated_array_width_mismatch_refuse/generated_array_width_mismatch_refuse.sv.json"
def stimulus : List SvState :=
  [[("x", LVec.ofNat 16 65535), ("taps", LVec.ofNat 16 65535)],
   [("x", LVec.lit "xxxxxxxxxxxxxxxx"), ("taps", LVec.ofNat 16 65535)],
   [("x", LVec.lit "zzzzzzzzzzzzzzzz"), ("taps", LVec.ofNat 16 65535)]]
def runWall : Res (List String) := do
  let d ← generatedArrayWidthMismatchRefuse.e 8 16 1
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "z"))
#guard match runWall with
  | .unsupported msg => msg.contains "Resize:target-narrower-than-expression"
  | _ => false
end Examples.«system-verilog».sem2.generated_array_width_mismatch_refuse
