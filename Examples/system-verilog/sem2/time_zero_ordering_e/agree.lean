import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.time_zero_ordering_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 timeZeroOrdering from
  "Examples/system-verilog/sem2/time_zero_ordering_e/time_zero_ordering_e.sv.json"

#guard match PDesign.instantiateE2 timeZeroOrdering.pdesign []
    (PDesign.surfaceFuel []) with
  | .ok E => (E.scheduleObligations.map fun o => (o.kind, o.signal)) ==
      [("Schedule:cross-step", "comb_value"),
       ("Schedule:edge-level", "comb_value")]
  | _ => false

def rowState (kvs : List (String × String)) : SvState :=
  kvs.filterMap fun (name, bits) =>
    (LVec.ofString? bits).map fun value => (name, value)

def runRows (d : CoreMemDesign) : CoreMemState →
    List (List (String × String)) → List (String × String) → List (String × String)
  | _, [], _ => []
  | state, row :: rest, _ =>
      match d.step state (rowState row) with
      | .ok before =>
          match d.step before (rowState [("clk", "1")]) with
          | .ok sampled =>
              let comb := SvState.showSignal (d.scalar.view sampled.scalar) "comb_value"
              let registered := SvState.showSignal (d.scalar.view sampled.scalar) "registered_value"
              match d.step sampled (rowState [("clk", "0")]) with
              | .ok returned =>
                  (comb, registered) :: runRows d returned rest []
              | _ => [("step", "error")]
          | _ => [("step", "error")]
      | _ => [("step", "error")]

def rows : List (List (String × String)) :=
  [[("clk", "0"), ("d", "0")],
   [("clk", "0"), ("d", "0")],
   [("clk", "0"), ("d", "1")],
   [("clk", "0"), ("d", "1")]]

#guard match PDesign.instantiateE2 timeZeroOrdering.pdesign []
    (PDesign.surfaceFuel []) with
  | .ok design => match design.startState with
      | .ok initial => runRows design initial rows [] ==
          [("0", "0"), ("0", "0"), ("1", "1"), ("1", "1")]
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.time_zero_ordering_e
