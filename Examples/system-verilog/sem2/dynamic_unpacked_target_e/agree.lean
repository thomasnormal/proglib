/- W27 source-shaped witness for a run-time index assignment into a fixed
   unpacked array. IEEE 1800-2023 §§7.4.6 and 11.5.1 require an x/z or
   out-of-range index to perform no write. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.dynamic_unpacked_target_e.agree

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 dynamicUnpackedTarget from
  "Examples/system-verilog/sem2/dynamic_unpacked_target_e/dynamic_unpacked_target_e.sv.json"

#guard match dynamicUnpackedTarget.e with
  | .ok d => d.memories.size == 1 && d.processes.size == 1 &&
      match d.memories[0]? with
      | some md => md.source.name == "cells" && md.shape.elemWidth == 8
      | _ => false
  | _ => false

#guard match dynamicUnpackedTarget.e with
  | .ok d => d.processes.toList.any (fun p =>
      match p with
      | .comb (.block _) => true
      | _ => false)
  | _ => false

def outputs : Res (List String) := do
  let d ← dynamicUnpackedTarget.e
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial
    [[("value", .ofNat 8 170), ("index", .ofNat 2 1)],
     [("value", .ofNat 8 170), ("index", .lit "xx")],
     [("value", .ofNat 8 170), ("index", .ofNat 2 3)]]
  .ok (rows.map fun st => SvState.showSignal (CoreMemState.view d st) "observed")

#guard outputs == .ok ["11101010", "01100000", "10001010"]

#print axioms CoreMemDesign.step

end Examples.«system-verilog».sem2.dynamic_unpacked_target_e.agree
