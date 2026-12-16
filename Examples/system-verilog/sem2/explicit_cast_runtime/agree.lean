import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.explicit_cast_runtime

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 explicitCastRuntime
  from "Examples/system-verilog/sem2/explicit_cast_runtime/explicit_cast_runtime.sv.json"

#guard match PDesign.instantiateCoreMem explicitCastRuntime.pdesign [] with
  | .ok _ => true
  | .unsupported _ | .timeout => false

def one (bits : String) : Res String := do
  let design ← PDesign.instantiateCoreMem explicitCastRuntime.pdesign []
  let rows ← runCoreMemRows design design.initial [[("i_req", LVec.lit bits)]]
  let state := rows.getD 0 design.initial
  pure (SvState.showSignal (CoreMemState.view design state) "o_y")

def outputs : Res (List String) := do
  let a ← one "101010101"
  let b ← one "111100111"
  let c ← one "101010100"
  let d ← one "1010x1x0x"
  let e ← one "zzzzzzzzz"
  pure [a, b, c, d, e]

#guard outputs == .ok ["001010", "000011", "000000", "00xxx0", "xxxxxx"]

end Examples.«system-verilog».sem2.explicit_cast_runtime
