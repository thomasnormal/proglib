import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.explicit_conversion_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 explicitConversionE from
  "Examples/system-verilog/sem2/explicit_conversion_e/explicit_conversion_e.sv.json"

#guard explicitConversionE.pdesign.crossCheck == []
#guard explicitConversionE.pdesign.functions.length == 1

def outputs : Res (List String) := do
  let d ← explicitConversionE.e
  let rows ← runCoreMemRows d d.initial
    [[("a", LVec.ofInt 8 0)], [("a", LVec.ofInt 8 1)],
     [("a", LVec.ofInt 8 248)], [("a", LVec.xVec 8)]]
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "y")

#guard outputs == .ok ["00001000", "00001001", "00000000", "xxxxxxxx"]
end Examples.«system-verilog».sem2.explicit_conversion_e
