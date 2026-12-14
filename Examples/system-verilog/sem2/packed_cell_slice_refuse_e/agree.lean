import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.packed_cell_slice_refuse_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 packedCellSliceRefuse from
  "Examples/system-verilog/sem2/packed_cell_slice_refuse_e/packed_cell_slice_refuse_e.sv.json"

def initialResult : Res String := do
  let d ← packedCellSliceRefuse.e 4 2
  let _ ← d.initialState
  .ok "ok"

#guard match initialResult with
  | .unsupported msg => msg == "unsupported expression 'PartSel:base'"
  | .ok _ | .timeout => false

end Examples.«system-verilog».sem2.packed_cell_slice_refuse_e
