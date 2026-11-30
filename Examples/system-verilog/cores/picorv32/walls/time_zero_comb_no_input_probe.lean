import LeanModels.Sv.Ingest2

open LeanModels.Sv

set_option maxRecDepth 100000 in
load_design_sv2 time_zero_comb_no_input_wall
  from "Examples/system-verilog/cores/picorv32/walls/time_zero_comb_no_input.sv.json"

#guard match time_zero_comb_no_input_wall.e with
  | .unsupported msg =>
      msg = "Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk' can race the mandatory always_comb time-zero activation; canonical E refuses the unresolved startup ordering"
  | _ => false
