import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.assignment_pattern_const_refuse

open LeanModels.Sv

#guard_msgs (drop error) in
load_design_sv2 assignmentPatternConstRefuse
  from "Examples/system-verilog/sem2/assignment_pattern_const_refuse/assignment_pattern_const_refuse.sv.json"

end Examples.«system-verilog».sem2.assignment_pattern_const_refuse
