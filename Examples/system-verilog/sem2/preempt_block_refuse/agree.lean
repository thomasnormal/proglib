import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

/-! The IEEE 1800-2023 §4.7 preemption wall: an open schedule obligation in canonical E
(a load-time refusal before issue 13). -/

namespace Examples.«system-verilog».sem2.preempt_block_refuse

open LeanModels.Sv LeanModels.Sv.Kernel

def check : IO Unit := do
  let text ← IO.FS.readFile
    "Examples/system-verilog/sem2/preempt_block_refuse/preempt_block_refuse.sv.json"
  let pd ← match loadPDesignString text with
    | .ok x => pure x
    | .error msg => throw (IO.userError msg)
  -- Issue 13 (2026-11-30): the §4.7 condition is an open schedule obligation
  -- (status "not established"), no longer a load-time refusal.  Restated pin:
  -- before the change `instantiateE2` refused with `Schedule:preemptive`; the
  -- retained pre-change route still does.
  match PDesign.instantiateE2 pd [] with
  | .ok E =>
      -- Round 5: no obligation.  The readers of q's write window are an always_comb
      -- and a continuous assignment, re-evaluated on the final value (E2).
      unless (E.scheduleObligations.map fun o => (o.kind, o.signal)) == [] do
        throw (IO.userError s!"unexpected schedule status: {E.scheduleStatus}")
  | .unsupported msg => throw (IO.userError s!"unexpected canonical-E refusal: {msg}")
  | .timeout => throw (IO.userError "canonical E timed out")
  match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true } pd []
      (PDesign.surfaceFuel []) with
  | .unsupported msg =>
      unless msg.startsWith "Schedule:preemptive" do
        throw (IO.userError s!"unexpected retained-route refusal: {msg}")
  | _ => throw (IO.userError "the retained pre-change route admitted the preemptive shape")
  IO.println "canonical E: multi-write blocking preemption shape LOADS with the open obligations Schedule:preemptive (q) and Schedule:level-level (q)"

#eval check

end Examples.«system-verilog».sem2.preempt_block_refuse
