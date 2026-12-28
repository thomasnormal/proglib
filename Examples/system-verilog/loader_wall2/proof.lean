import LeanModels.Sv.Ingest2
open LeanModels.Sv
load_design_sv2 beside from "Examples/system-verilog/loader_wall2/array_beside_child.sv.json"
load_design_sv2 fromChild from "Examples/system-verilog/loader_wall2/array_from_child_output.sv.json"
load_design_sv2 withoutChild from "Examples/system-verilog/loader_wall2/array_without_child.sv.json"
#check beside.e
#check fromChild.e
#check withoutChild.e
