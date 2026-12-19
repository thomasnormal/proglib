import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.enum_width5_cast

/- The package-enum explicit conversion is intentionally a loud refusal.  The
   parser-native `ConversionExpression:Explicit` node is retained in the
   envelope, while the simulator rows remain in `check.py` and cases2. -/

#guard_msgs (drop error) in
load_design_sv2 enumWidth5Cast
  from "Examples/system-verilog/sem2/enum_width5_cast/enum_width5_cast.sv.json"

end Examples.«system-verilog».sem2.enum_width5_cast
