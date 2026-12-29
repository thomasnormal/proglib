import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.default_clocking_empty_e

open LeanModels.Sv

load_design_sv2 defaultClockingEmpty
  from "Examples/system-verilog/sem2/default_clocking_empty_e/default_clocking_empty_e.sv.json"

#guard defaultClockingEmpty.pdesign.others == []
#guard defaultClockingEmpty.pdesign.decls.any (fun d => d.name == "r")
#guard defaultClockingEmpty.pdesign.processes.any (fun p =>
  match p with | .alwaysFF .. => true | _ => false)

end Examples.«system-verilog».sem2.default_clocking_empty_e
