import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.package_defaults_e
open LeanModels.Sv LeanModels.Sv.Kernel

#guard_msgs (drop error) in
load_design_sv2 p from "Examples/system-verilog/sem2/package_defaults_e/package_defaults_e.sv.json"

end Examples.«system-verilog».sem2.package_defaults_e
