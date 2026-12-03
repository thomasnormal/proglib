/- Canonical-E containment for runtime unpacked-array assignment targets in
   source-level always @* processes. The parser marks each target as
   AssignmentExpression:target, so E must refuse instead of returning x. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.h45_array_index_alias
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 h45ArrayIndexAlias from
  "Examples/system-verilog/sem2/h45_array_index_alias/h45_array_index_alias.sv.json"
#guard match PDesign.instantiateE2 h45ArrayIndexAlias.pdesign [] with
  | .unsupported msg => msg.startsWith "AssignmentExpression:target"
  | _ => false
end Examples.«system-verilog».sem2.h45_array_index_alias
