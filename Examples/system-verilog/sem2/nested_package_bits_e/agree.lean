import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.nested_package_bits_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 nestedPackageBits from
  "Examples/system-verilog/sem2/nested_package_bits_e/nested_package_bits_e.sv.json"

private def outputs : Res (List String) := do
  let d ← nestedPackageBits.e
  let rows ← runCoreMemRows d d.initial [[("d", LVec.ofNat 8 0xa5)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard match nestedPackageBits.e with
  | .ok d => d.memories.size == 0 && d.processes.size == 2
  | _ => false

#guard outputs == .ok ["10100101"]

end Examples.«system-verilog».sem2.nested_package_bits_e
