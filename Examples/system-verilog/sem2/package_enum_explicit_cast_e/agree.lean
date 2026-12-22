import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.package_enum_explicit_cast_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 packageEnumExplicitCast
  from "Examples/system-verilog/sem2/package_enum_explicit_cast_e/package_enum_explicit_cast_e.sv.json"
def stimulus : List SvState :=
  [[("a", LVec.ofNat 8 0)], [("a", LVec.ofNat 8 0x5A)],
   [("a", LVec.ofNat 8 0xFF)], [("a", LVec.lit "x0010101")],
   [("a", LVec.lit "z0010101")]]
def outputs : Res (List String) := do
  let d ← packageEnumExplicitCast.e
  let rows ← runCoreMemRows d d.initial stimulus
  .ok (rows.map (fun s => SvState.showSignal (CoreMemState.view d s) "y"))
#guard outputs == .ok ["0000000010100110", "0000000011111100",
  "0000000001011001", "00000000x0110011", "00000000x0110011"]
end Examples.«system-verilog».sem2.package_enum_explicit_cast_e
