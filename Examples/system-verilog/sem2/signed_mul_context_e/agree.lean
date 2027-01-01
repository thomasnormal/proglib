import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.signed_mul_context_e
open LeanModels.Sv
open LeanModels.Sv.Kernel
load_design_sv2 signedMulContext from
  "Examples/system-verilog/sem2/signed_mul_context_e/signed_mul_context_e.sv.json"

/-- Compare the compiled assignment and runtime evaluator with the same
source rows, including a nonrepresentable nine-bit product of each sign. -/
def products : Res (List (String × String)) := do
  let d ← signedMulContext.sem
  let some (CoreMemProc.assign (.ident "p") rhs) := d.processes[0]? | .unsupported "missing product"
  let inputs := [("01000000", "00000100"), ("01000000", "00001000"),
                 ("11000000", "00001001"), ("00000011", "00000101"),
                 ("xxxxxxxx", "00000100"), ("zzzzzzzz", "00000100"),
                 ("01000000", "xxxxxxxx"), ("01000000", "zzzzzzzz")]
  let rows ← runCoreMemRows d d.initial (inputs.map fun (w, x) =>
    [("clk", .ofNat 1 0), ("a", .ofNat 1 0), ("w", .lit w), ("x", .lit x)])
  rows.mapM fun st => do
    let v ← d.evalAssignExprLocals d.env d.elems st (some 17) [] rhs
    .ok (SvState.showSignal (st.view d) "p", SvState.showSignal [("p", v)] "p")

#guard products == .ok (["00000000100000000", "00000001000000000",
  "11111110111000000", "00000000000001111", "xxxxxxxxxxxxxxxxx",
  "xxxxxxxxxxxxxxxxx", "xxxxxxxxxxxxxxxxx", "xxxxxxxxxxxxxxxxx"].map fun p => (p, p))

load_design_sv2 controls from
  "Examples/system-verilog/sem2/signed_mul_context_e/controls.sv.json"
#guard match controls.sem with
  | .ok _ => true
  | _ => false
end Examples.«system-verilog».sem2.signed_mul_context_e
