import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.timed_event_loop_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 timedEventLoopE from
  "Examples/system-verilog/sem2/timed_event_loop_e/timed_event_loop_e.sv.json"
#guard timedEventLoopE.pdesign.others == []

/-! Issue 13 (audit finding 4, 2026-12-02): the source process is `always @*`.  The
extractor's E1 lowering marks it `always_star_lowered`, and ingestion now keeps its source
kind (`PProcess.alwaysImplicit`) instead of an always_comb, so it has no time-zero run
(IEEE 1800-2023 §9.2.2.2.2).  Restated pins: this receipt used to pin the run2 route's
`Process2.alwaysComb` and its rows; those held only while the lowering turned the source into
an always_comb.  The frozen run2 route has no implicit process and now refuses it loudly; the
same rows run on canonical E, where the cases2.json row `timed_event_loop_e` compares them with
both simulators. -/
#guard match timedEventLoopE.pdesign.processes with
  | [.alwaysImplicit _] => true
  | _ => false

def rows : List SvState :=
  [[("x", LVec.lit "00000000")], [("x", LVec.lit "00000001")],
   [("x", LVec.lit "10100100")], [("x", LVec.lit "11111111")],
   [("x", LVec.lit "xxxxxxxx")]]

def outputs : Res (List String) := do
  let rows ← run2 timedEventLoopE.sem σ_src 4096 rows
  pure (rows.map (SvState.showSignal · "y"))

#guard match outputs with
  | .unsupported msg => msg.contains "ProceduralBlockSymbol:Always"
  | _ => false

def outputsE : Res (List String) := do
  let E ← timedEventLoopE.e
  let st0 ← E.startState
  let (_, outs) ← rows.foldlM (fun (acc : CoreMemState × List String) row => do
      let st ← E.step acc.1 row
      pure (st, acc.2 ++ [SvState.showSignal (E.scalar.view st.scalar) "y"])) (st0, [])
  pure outs

#guard outputsE == .ok ["0000", "0000", "0111", "0111", "0000"]
end Examples.«system-verilog».sem2.timed_event_loop_e
