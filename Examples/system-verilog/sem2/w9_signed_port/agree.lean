import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem
namespace Examples.«system-verilog».sem2.w9_signed_port.agree
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 p05OutputPort from "Examples/system-verilog/sem2/w9_signed_port/p05_output_port.sv.json"
load_design_sv2 p09WirePortSc from "Examples/system-verilog/sem2/w9_signed_port/p09_wire_port_sc.sv.json"
#guard match PDesign.instantiateE2H p05OutputPort.pdesign p05OutputPort.plib [4] with
  | .unsupported msg => msg.startsWith "PortConn:signed-width"
  | _ => false
#guard match PDesign.instantiateE2H p09WirePortSc.pdesign p09WirePortSc.plib [4] with
  | .unsupported msg => msg.startsWith "PortConn:signed-width"
  | _ => false
end Examples.«system-verilog».sem2.w9_signed_port.agree
