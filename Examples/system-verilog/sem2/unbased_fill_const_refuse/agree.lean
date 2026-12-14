import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.unbased_fill_const_refuse

open LeanModels.Sv

/-! Canonical E refuses the unbased-unsized literal in this constant context
instead of selecting a context width that is not present in the AST node. -/
#guard_msgs (drop error) in
load_design_sv2 unbasedFillConstRefuse from
  "Examples/system-verilog/sem2/unbased_fill_const_refuse/unbased_fill_const_refuse.sv.json"

end Examples.«system-verilog».sem2.unbased_fill_const_refuse
