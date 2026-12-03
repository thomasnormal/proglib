import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.derived_clock_w8.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 derivedClockW8 from "Examples/system-verilog/sem2/derived_clock_w8/derived_clock_w8.sv.json"
#guard match derivedClockW8.e with
  | .unsupported msg => msg == "Event:edge-blocking-race: 4.7/10.4.1: same-edge blocking read/write processes have schedule-dependent visibility; canonical E refuses the race"
  | _ => false
end Examples.«system-verilog».sem2.derived_clock_w8.agree
