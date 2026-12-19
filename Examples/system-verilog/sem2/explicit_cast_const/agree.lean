import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.explicit_cast_const

open LeanModels.Sv LeanModels.Sv.Kernel

#guard_msgs (drop error) in
load_design_sv2 explicitCastConst
  from "Examples/system-verilog/sem2/explicit_cast_const/explicit_cast_const.sv.json"

end Examples.«system-verilog».sem2.explicit_cast_const
