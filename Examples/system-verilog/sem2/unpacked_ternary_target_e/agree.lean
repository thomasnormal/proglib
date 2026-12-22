/- The colon in a ternary index must not turn an unpacked target into a packed
   part-select refusal. The parser-native target remains an §10.3 boundary. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.unpacked_ternary_target_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 unpackedTernaryTargetE from
  "Examples/system-verilog/sem2/unpacked_ternary_target_e/unpacked_ternary_target_e.sv.json"
#guard match PDesign.instantiateE2 unpackedTernaryTargetE.pdesign [] with
  | .unsupported msg => msg ==
      "AssignmentExpression:target: IEEE 1800-2023 §10.3: dynamic unpacked-array element assignment target is outside canonical E's memory-target evaluator"
  | _ => false
end Examples.«system-verilog».sem2.unpacked_ternary_target_e
