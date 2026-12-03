import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.function_argument_mode_refuse

/- The two envelopes are expected to stop at the parser-shaped formal-mode
   refusal. The receipt checker verifies the exact diagnostic text. -/
load_design_sv2 outputFormal
  from "Examples/system-verilog/sem2/function_argument_mode_refuse/output_formal.sv.json"

load_design_sv2 refFormal
  from "Examples/system-verilog/sem2/function_argument_mode_refuse/ref_formal.sv.json"

#guard outputFormal.pdesign.others.any fun (kind, _) => kind == "SubroutineSymbol:formal"
#guard refFormal.pdesign.others.any fun (kind, _) => kind == "SubroutineSymbol:formal"

end Examples.«system-verilog».sem2.function_argument_mode_refuse
