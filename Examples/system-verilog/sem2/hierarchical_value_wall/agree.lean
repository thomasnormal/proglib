/-
Canonical-E receipt for the hierarchical value expression in IEEE 1800-2023
§23.6. The parser-shaped dotted identifier is retained, and the execution
tier refuses it because hierarchy lookup is not part of this profile.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.hierarchical_value_wall.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 hierarchicalValueWall
  from "Examples/system-verilog/sem2/hierarchical_value_wall/hierarchical_value_wall.sv.json"

#guard match hierarchicalValueWall.pdesign.processes with
  | [.assign "result"
      (.ident "u.internal_value")] => true
  | _ => false

#guard hierarchicalValueWall.pdesign.others == []

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem hierarchicalValueWall.pdesign []
  let rows ← runCoreMemRows d d.initial [[], []]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "result")

#guard match outputs with
  | .unsupported "unknown identifier 'u.internal_value' (not a declared signal)" => true
  | _ => false

end Examples.«system-verilog».sem2.hierarchical_value_wall.agree
