import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace RuntimeUnpackedRangeLabels
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 runtimeUnpackedRangeLabels from "Examples/system-verilog/sem2/runtime_unpacked_range_labels_e/runtime_unpacked_range_labels_e.sv.json"
def outputs : Res (List (List String)) := do
  let d ← runtimeUnpackedRangeLabels.e
  let initial ← d.initialState
  let rows ← runCoreMemRows d initial
    [ [ ("v", .ofNat 8 170), ("si", .ofNat 3 6), ("ui", .ofNat 3 0) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 7), ("ui", .ofNat 3 1) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 0), ("ui", .ofNat 3 2) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 1), ("ui", .ofNat 3 3) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 2), ("ui", .ofNat 3 2) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 3), ("ui", .ofNat 3 3) ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 0), ("ui", .ofNat 3 5) ],
      [ ("v", .ofNat 8 170), ("si", .lit "xxx"), ("ui", .lit "xxx") ],
      [ ("v", .ofNat 8 170), ("si", .ofNat 3 6), ("ui", .ofNat 3 6) ] ]
  .ok (rows.map fun st =>
    let view := CoreMemState.view d st
    [SvState.showSignal view "n_s", SvState.showSignal view "n_u",
     SvState.showSignal view "d_s", SvState.showSignal view "d_u",
     SvState.showSignal view "z_s", SvState.showSignal view "z_u",
     SvState.showSignal view "a_s", SvState.showSignal view "a_u",
     SvState.showSignal view "p_s", SvState.showSignal view "p_u"])

#guard outputs == .ok [
  ["11101111", "01010111", "10111000", "01010111", "01010111", "10111000", "01010111", "11101111", "01010111", "01010111"],
  ["01010111", "10111000", "01010111", "11101111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111"],
  ["01010111", "01010111", "01010111", "01010111", "10111000", "01010111", "11101111", "01010111", "01010111", "11101111"],
  ["10111000", "01010111", "11101111", "01010111", "01010111", "11101111", "01010111", "10111000", "01010111", "01010111"],
  ["01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "11101111", "11101111"],
  ["01010111", "01010111", "01010111", "01010111", "11101111", "11101111", "10111000", "10111000", "01010111", "01010111"],
  ["01010111", "01010111", "01010111", "01010111", "10111000", "01010111", "11101111", "01010111", "01010111", "10111000"],
  ["01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111"],
  ["11101111", "01010111", "10111000", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111", "01010111"]]
#eval outputs
end RuntimeUnpackedRangeLabels
