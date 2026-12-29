import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.rbw_nested12.agree
open LeanModels.Sv
open LeanModels.Sv.Kernel
set_option maxRecDepth 100000 in
load_design_sv2 design from "Examples/system-verilog/sem2/rbw_nested12/rbw_nested12.sv.json"
#guard match design.e with | .ok _ => true | _ => false
end Examples.«system-verilog».sem2.rbw_nested12.agree
