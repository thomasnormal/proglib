/- Refusal receipt for the legal generated child output wire.
   IEEE 1800-2023 §§23.3.3 and 27.4 retain the net port and generated
   instance connection. The current canonical E tier keeps this source loud
   at PortSymbol:net-z until generated net-element storage is modelled. -/
import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.hierarchy_child_memory_e.agree
open LeanModels.Sv
load_design_sv2 hierarchyChildMemory from
  "Examples/system-verilog/sem2/hierarchy_child_memory_e/hierarchy_child_memory_e.sv.json"
#guard hierarchyChildMemory.pdesign.others.any
  (fun e => e.1 == "PortSymbol:net-z" && e.2 == "qgen")
end Examples.«system-verilog».sem2.hierarchy_child_memory_e.agree
