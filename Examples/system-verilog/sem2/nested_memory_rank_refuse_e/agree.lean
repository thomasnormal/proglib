import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.nested_memory_rank_refuse_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 nestedMemoryRankRefuse from
  "Examples/system-verilog/sem2/nested_memory_rank_refuse_e/nested_memory_rank_refuse_e.sv.json"

def initialResult : Res String := do
  let d ← nestedMemoryRankRefuse.e 4 2 2
  let _ ← d.initialState
  .ok "ok"

#guard match initialResult with
  | .unsupported msg => msg == "decl 'tree': nested unpacked memory rank outside E (UnpackedDecl:rank)"
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.nested_memory_rank_refuse_e
