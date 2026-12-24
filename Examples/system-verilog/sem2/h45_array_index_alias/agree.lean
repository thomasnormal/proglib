/- Canonical-E containment for runtime unpacked-array assignment targets in
   source-level always @* processes. Slang rejects this source first because
   the implicit-event body infers a latch, so the canonical E admission result
   retains that diagnostic. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle
namespace Examples.«system-verilog».sem2.h45_array_index_alias
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 h45ArrayIndexAlias from
  "Examples/system-verilog/sem2/h45_array_index_alias/h45_array_index_alias.sv.json"
def refusal : Res (List SvState) := do
  let d ← instantiateMem2 h45ArrayIndexAlias.pdesign []
  runMem2 d 20 [[("i", LVec.ofNat 1 0), ("j", LVec.ofNat 1 1),
    ("a", LVec.ofNat 1 1), ("b", LVec.ofNat 1 0)]]
#guard match refusal with
  | .unsupported msg => msg.startsWith "TimedStatement:ImplicitEventControl"
  | _ => false
end Examples.«system-verilog».sem2.h45_array_index_alias
