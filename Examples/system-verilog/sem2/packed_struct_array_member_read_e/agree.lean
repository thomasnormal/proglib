import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.packed_struct_array_member_read_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 packedStructArrayMemberRead from
  "Examples/system-verilog/sem2/packed_struct_array_member_read_e/packed_struct_array_member_read_e.sv.json"

#eval match PDesign.instantiateE2 packedStructArrayMemberRead.pdesign []
    (PDesign.surfaceFuel []) with
  | .ok d => match d.initialState with
    | .ok st => match d.step st [] with
      | .unsupported msg => msg
      | .ok _ => "ok"
      | .timeout => "timeout"
    | .unsupported msg => msg
    | .timeout => "initial-timeout"
  | .unsupported msg => msg
  | .timeout => "instantiate-timeout"

#guard match PDesign.instantiateE2 packedStructArrayMemberRead.pdesign []
    (PDesign.surfaceFuel []) with
  | .ok d => match d.initialState with
      | .unsupported msg => msg == "unsupported expression 'MemberAccessExpression:packed-array-chain'"
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.packed_struct_array_member_read_e
