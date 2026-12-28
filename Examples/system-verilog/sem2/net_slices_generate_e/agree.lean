import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.net_slices_generate_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 netSlicesGenerate from
  "Examples/system-verilog/sem2/net_slices_generate_e/net_slices_generate_e.sv.json"
def stimuli : List SvState :=
  [[("x", LVec.ofNat 12 0x123)], [("x", LVec.ofNat 12 0xabc)], [("x", LVec.ofNat 12 0xff0)]]
def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem netSlicesGenerate.pdesign []
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")
#guard match outputs with
  | .ok rows => rows == ["111011011100", "010101000011", "000000001111"]
  | _ => false
end Examples.«system-verilog».sem2.net_slices_generate_e
