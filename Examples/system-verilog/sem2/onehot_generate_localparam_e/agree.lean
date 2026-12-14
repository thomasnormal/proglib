import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.onehot_generate_localparam_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 onehotGenerateLocalparamE from
  "Examples/system-verilog/sem2/onehot_generate_localparam_e/onehot_generate_localparam_e.sv.json"

def stimulus : List SvState :=
  [[("i_req", LVec.ofNat 2 0)],
   [("i_req", LVec.ofNat 2 1)],
   [("i_req", LVec.ofNat 2 2)],
   [("i_req", LVec.ofNat 2 3)],
   [("i_req", LVec.lit "0x")],
   [("i_req", LVec.lit "x0")],
   [("i_req", LVec.lit "z1")],
   [("i_req", LVec.lit "1z")]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem onehotGenerateLocalparamE.pdesign [2]
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "o_pick")

#guard outputs == .ok ["00", "01", "10", "11", "0x", "x0", "x1", "1x"]

end Examples.«system-verilog».sem2.onehot_generate_localparam_e
