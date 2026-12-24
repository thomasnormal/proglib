/- W27 source-shaped witness for a ternary-indexed run-time assignment into a
   fixed unpacked array. IEEE 1800-2023 §§7.4.6 and 11.5.1 require an x/z or
   out-of-range index to perform no write. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.unpacked_ternary_target_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 unpackedTernaryTargetE from
  "Examples/system-verilog/sem2/unpacked_ternary_target_e/unpacked_ternary_target_e.sv.json"
#guard match PDesign.instantiateCoreMem unpackedTernaryTargetE.pdesign [] with
  | .ok _ => true
  | _ => false
def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem unpackedTernaryTargetE.pdesign []
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial
    [[("i", .lit "x"), ("a", .ofNat 1 1)],
     [("i", .ofNat 1 0), ("a", .ofNat 1 1)],
     [("i", .ofNat 1 1), ("a", .ofNat 1 1)]]
  .ok (rows.map fun st => SvState.showSignal (CoreMemState.view d st) "y0" ++ "," ++
    SvState.showSignal (CoreMemState.view d st) "y1")
#guard outputs == .ok ["x,x", "x,1", "1,1"]
#print axioms CoreMemDesign.step
end Examples.«system-verilog».sem2.unpacked_ternary_target_e
