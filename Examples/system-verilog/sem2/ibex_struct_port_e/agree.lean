import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.ibex_struct_port_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 ibexStructPort from
  "Examples/system-verilog/sem2/ibex_struct_port_e/ibex_struct_port_e.sv.json"
private def stimuli : List SvState :=
  [[("source", LVec.lit "00000")],
   [("source", LVec.lit "10101")],
   [("source", LVec.lit "xxxxz")],
   [("source", LVec.lit "zzzzx")]]
def outputs : Res (List String) := do
  let d ← ibexStructPort.e
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "result")
#guard outputs == .ok ["0000", "1010", "xxxx", "zzzz"]
end Examples.«system-verilog».sem2.ibex_struct_port_e
