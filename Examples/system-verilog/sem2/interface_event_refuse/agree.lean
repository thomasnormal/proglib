import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.interface_event_refuse
open LeanModels.Sv

load_design_sv2 interfaceEventRefuse
  from "Examples/system-verilog/sem2/interface_event_refuse/interface_event_refuse.sv.json"

#guard interfaceEventRefuse.pdesign.processes.length == 1

end Examples.«system-verilog».sem2.interface_event_refuse
