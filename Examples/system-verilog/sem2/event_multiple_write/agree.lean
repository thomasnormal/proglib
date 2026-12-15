import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.event_multiple_write

open LeanModels.Sv

load_design_sv2 eventMultipleWrite
  from "Examples/system-verilog/sem2/event_multiple_write/event_multiple_write.sv.json"

#guard eventMultipleWrite.pdesign.others == []

end Examples.«system-verilog».sem2.event_multiple_write
