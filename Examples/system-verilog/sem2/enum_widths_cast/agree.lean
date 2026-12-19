import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.enum_widths_cast

/- The package-enum explicit conversions are intentionally loud refusals.  The
   parser-native `ConversionExpression:Explicit` nodes remain in the
   envelope, while all simulator rows stay in `check.py` and cases2. -/

#guard_msgs (drop error) in
load_design_sv2 enumWidthsCast
  from "Examples/system-verilog/sem2/enum_widths_cast/enum_widths_cast.sv.json"

end Examples.«system-verilog».sem2.enum_widths_cast
