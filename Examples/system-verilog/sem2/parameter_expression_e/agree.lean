import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.parameter_expression_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 parameterExpressionE from
  "Examples/system-verilog/sem2/parameter_expression_e/parameter_expression_e.sv.json"

#guard parameterExpressionE.pdesign.packageParams.map (fun (packageName, parameter) =>
    (packageName, parameter.name, parameter.resolved?)) ==
  [("parameter_expression_pkg", "DEPTH", some 64),
   ("parameter_expression_pkg", "ADDR_W", some 6)]
#guard parameterExpressionE.pdesign.processes.length == 1

def stimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 0), ("d", LVec.lit "x")],
   [("clk", LVec.ofNat 1 1), ("d", LVec.lit "x")],
   [("clk", LVec.ofNat 1 0), ("d", LVec.lit "z")],
   [("clk", LVec.ofNat 1 1), ("d", LVec.lit "z")]]

def outputs : Res (List String) := do
  let d ← PDesign.instantiateCoreMem parameterExpressionE.pdesign []
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map fun s => SvState.showSignal (CoreMemState.view d s) "q")

#guard outputs == .ok ["xxxxxx", "000000", "000000", "000000", "000000", "000000", "000000", "000000"]

end Examples.«system-verilog».sem2.parameter_expression_e
