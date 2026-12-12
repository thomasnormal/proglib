import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.packed_struct_array_member_read_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 packedStructArrayMemberRead from
  "Examples/system-verilog/sem2/packed_struct_array_member_read_e/packed_struct_array_member_read_e.sv.json"

private def stimuli : List SvState := [
  [("tbl", LVec.lit "101010111010101000111100001000011110"), ("idx", LVec.ofNat 2 0)],
  [("tbl", LVec.lit "101010111010101000111100001000011110"), ("idx", LVec.ofNat 2 1)],
  [("tbl", LVec.lit "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"), ("idx", LVec.ofNat 2 0)]
]

private def outputs : Res (List String) := do
  let d ← PDesign.instantiateE2 packedStructArrayMemberRead.pdesign [] (PDesign.surfaceFuel [])
  let rows ← runCoreMemRows d d.initial stimuli
  .ok (rows.map fun s => String.intercalate "," [
    SvState.showSignal (CoreMemState.view d s) "o_ent",
    SvState.showSignal (CoreMemState.view d s) "o_v"])


#guard match outputs with
  | .ok ["000011110,0", "111100001,0", "xxxxxxxxx,x"] => true
  | _ => false

end Examples.«system-verilog».sem2.packed_struct_array_member_read_e
