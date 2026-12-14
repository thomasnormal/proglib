import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.generate_chain_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 generateChain from
  "Examples/system-verilog/sem2/generate_chain_e/generate_chain_e.sv.json"

#guard generateChain.pdesign.name == "generate_chain_e"
#guard match PDesign.instantiateCoreMem generateChain.pdesign [] with
  | .unsupported msg =>
      msg == "generate if: constant function 'geom_pkg::legal': package-scoped parameter 'geom_pkg::SHIFT'"
  | _ => false

end Examples.«system-verilog».sem2.generate_chain_e
