import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.explicit_cast_enum_arith

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 explicitCastEnumArith
  from "Examples/system-verilog/sem2/explicit_cast_enum_arith/explicit_cast_enum_arith.sv.json"

#guard explicitCastEnumArith.e matches .ok _

def one (bits : String) : Res (String × String) := do
  let design ← explicitCastEnumArith.e
  let rows ← runCoreMemRows design design.initial [[("i_op", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_delta",
        SvState.showSignal (CoreMemState.view design state) "o_negative")

#guard one "0011" == .ok ("1", "0")
#guard one "1101" == .ok ("0", "1")
#guard one "1111" == .ok ("0", "0")

end Examples.«system-verilog».sem2.explicit_cast_enum_arith
