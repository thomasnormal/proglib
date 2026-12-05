/-
Issue 13: an always_comb that writes a private intermediate `t` and then the
shared signal `u` once, read by a flop.  Canonical E used to refuse it
(`Event:time-zero`, and behind it `Schedule:preemptive`).  Owner ruling
2026-11-29: a scheduling race is a proof obligation plus a loud status, never a
load-time refusal.  The design now loads and runs on canonical E.  A run starts
at `CoreMemDesign.startState` (time zero with every input x, then `clk` driven to
0 at a later time), so the input-edge time-zero race itself does not arise in a
run.  Round 5: obligations come from one definition (every pair of processes whose
order the standard leaves open in some step of the stimulus contract, unless an
exemption E1-E3 applies); this module has none, and the status of every design is
still "not established" (the exemptions are argued, not theorems).  The rows below are the runner's row protocol
(harness/sv/runner_ecanon.lean: `startState`, then per row the data inputs and
settle, the clock edge, sample, the clock back).  The expected values are Icarus Verilog 13.0
(devel) and Xcelium 26.09-s001 on the same protocol (README.md); they are
agreement on these rows, not a schedule-independence claim.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.issue13_schedule_status_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 staged from "Examples/system-verilog/sem2/issue13_schedule_status_e/staged.sv.json"
load_design_sv2 s2_exposed from "Examples/system-verilog/sem2/issue13_schedule_status_e/s2_exposed.sv.json"
load_design_sv2 s3_default from "Examples/system-verilog/sem2/issue13_schedule_status_e/s3_default.sv.json"
load_design_sv2 s4_assign from "Examples/system-verilog/sem2/issue13_schedule_status_e/s4_assign.sv.json"
load_design_sv2 s5_local from "Examples/system-verilog/sem2/issue13_schedule_status_e/s5_local.sv.json"

/-- The open obligations of a loaded design, as (kind, signal). -/
def obligations (r : Res CoreMemDesign) : List (String × String) :=
  match r with
  | .ok E => E.scheduleObligations.map fun o => (o.kind, o.signal)
  | .timeout => [("timeout", "")]
  | .unsupported m => [("refused", m)]

def status (r : Res CoreMemDesign) : String :=
  match r with
  | .ok E => E.scheduleStatus
  | .timeout => "timeout"
  | .unsupported m => "refused: " ++ m

/-! The designs load. The current-master classifier retains one
`Schedule:cross-step` obligation on the shared `u` location in each shape.
The status remains "not established", so the matching rows below do not claim
schedule independence. -/
def crossStep : List (String × String) := [("Schedule:cross-step", "u")]
#guard obligations staged.e == crossStep
#guard obligations s2_exposed.e == crossStep
#guard obligations s3_default.e == crossStep
#guard obligations s5_local.e == crossStep
#guard obligations s4_assign.e == crossStep
#guard match staged.e with
  | .ok E => match E.edgeInputLevels with
    | .ok levels => levels == [("clk", LVec.ofNat 1 0)]
    | _ => false
  | _ => false

/-! The status is never "established". -/
#guard (status staged.e).startsWith
  "schedule independence: not established: Schedule:cross-step"
#guard (status s4_assign.e).startsWith
  "schedule independence: not established: Schedule:cross-step"

/-! The retained pre-change instantiation still refuses (first at the input-edge
time-zero check), and admits the continuous-assignment variant. -/
def refusing (pd : PDesign) : Res CoreMemDesign :=
  PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true } pd []
    (PDesign.surfaceFuel [])

#guard match refusing staged.pdesign with
  | .unsupported m => m.startsWith "Event:time-zero: 4.7/9.2.2.2.2: input edge 'clk'"
  | _ => false
#guard match refusing s4_assign.pdesign with
  | .ok _ => true
  | _ => false

/-! Rows. -/
def rowState (kvs : List (String × String)) : SvState :=
  kvs.filterMap fun (n, b) => (LVec.ofString? b).map fun v => (n, v)

def runRows (d : CoreMemDesign) (sig : String) :
    CoreMemState → List (List (String × String)) → List String
  | _, [] => []
  | st, row :: rest =>
      match d.step st (rowState row) with
      | .ok before =>
          match d.step before (rowState [("clk", "1")]) with
          | .ok sampled =>
              let v := SvState.showSignal (d.scalar.view sampled.scalar) sig
              match d.step sampled (rowState [("clk", "0")]) with
              | .ok returned => v :: runRows d sig returned rest
              | _ => ["step error"]
          | _ => ["step error"]
      | _ => ["step error"]

def rowsOf (r : Res CoreMemDesign) (sig : String) (rows : List (List (String × String))) :
    List String :=
  match r with
  | .ok d =>
      match d.startState with
      | .ok st1 => runRows d sig st1 rows
      | _ => ["start error"]
  | _ => ["refused"]

def stimulus : List (List (String × String)) :=
  [[("a", "0"), ("b", "0")], [("a", "0"), ("b", "1")], [("a", "1"), ("b", "0")],
   [("a", "1"), ("b", "1")], [("a", "x"), ("b", "0")]]

#guard rowsOf staged.e "q" stimulus == ["1", "0", "0", "1", "x"]
#guard rowsOf s2_exposed.e "q" stimulus == ["1", "0", "0", "1", "x"]
#guard rowsOf s3_default.e "q" stimulus == ["1", "0", "0", "1", "1"]
#guard rowsOf s4_assign.e "q" stimulus == ["1", "0", "0", "1", "x"]
#guard rowsOf s5_local.e "q" stimulus == ["1", "0", "0", "1", "x"]

end Examples.«system-verilog».sem2.issue13_schedule_status_e
