import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.const_fn_pkg_array_signal

open LeanModels.Sv

#guard_msgs (drop error) in
load_design_sv2 constFnPkgArraySignal
  from "Examples/system-verilog/sem2/const_fn_pkg_array_signal/const_fn_pkg_array_signal.sv.json"

end Examples.«system-verilog».sem2.const_fn_pkg_array_signal
