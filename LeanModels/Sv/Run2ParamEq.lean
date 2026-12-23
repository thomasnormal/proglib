import LeanModels.Sv.Sem2Run
import LeanModels.Sv.Hier2
namespace LeanModels.Sv
@[simp] theorem run2Clock?_eq_Process2_clock? (p : Process2) :
    run2Clock? p = p.clock? := by
  cases p <;> rfl
@[simp] theorem run2Clock?_instProcess2_assign
    (env : IEnv) (elems : List (String × Nat)) (t : String) (e : PExpr) :
    run2Clock? (instProcess2 env elems (.assign t e)) = none := by
  cases h : env.widths.lookup t <;> simp [instProcess2, h, run2Clock?]
@[simp] theorem run2SignalEvent_instProcess2_assign
    (env : IEnv) (elems : List (String × Nat)) (t : String) (e : PExpr) :
    (match instProcess2 env elems (.assign t e) with
     | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
     | _ => false) = false := by
  cases h : env.widths.lookup t <;> simp [instProcess2, h]
@[simp] theorem run2SignalEvent_assign_alwaysFF
    (env : IEnv) (elems : List (String × Nat)) (t : String) (e : PExpr)
    (c : String) (b : PStmt) :
    ((match instProcess2 env elems (.assign t e) with
      | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
      | _ => false) ||
     (match instProcess2 env elems (.alwaysFF c b) with
      | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
      | _ => false)) = false := by
  cases h : env.widths.lookup t <;> simp [instProcess2, h]
@[simp] theorem run2SignalEvent_assign_alwaysFF_any
    (env : IEnv) (elems : List (String × Nat)) (t : String) (e : PExpr)
    (c : String) (b : PStmt) :
    ([instProcess2 env elems (.assign t e),
      instProcess2 env elems (.alwaysFF c b)]).any (fun p =>
        match p with
        | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
        | _ => false) = false := by
  simp only [List.any_cons, List.any_nil]
  exact run2SignalEvent_assign_alwaysFF env elems t e c b
@[simp] theorem run2Clock?_instProcess2_alwaysFF
    (env : IEnv) (elems : List (String × Nat)) (c : String) (b : PStmt) :
    run2Clock? (instProcess2 env elems (.alwaysFF c b)) = some c := by
  rfl
@[simp] theorem run2Clock?_instProcess2_alwaysPlain
    (env : IEnv) (elems : List (String × Nat)) (c : String) (b : PStmt) :
    run2Clock? (instProcess2 env elems (.alwaysPlain c b)) = some c := by
  rfl
 theorem run2ClockGuard_driverGuard
    (d : Design2) (names inputs : List String)
    (h : run2ClockGuard d = .ok ()) :
    run2ClockGuard (d.driverGuard names inputs) = .ok () := by
  unfold Design2.driverGuard
  split
  · exact h
  · let loud : Process2 := .unsupported "PortConn:driver"
        (driversMsg d.name names inputs d.processes.toList)
    have hfilter : List.filterMap run2Clock? [loud] = [] := by
      rfl
    have hnames : run2ClockNames
        ({ d with processes := d.processes.push loud } : Design2) =
        run2ClockNames d := by
      simp only [run2ClockNames, Array.toList_push, List.filterMap_append, hfilter,
        List.append_nil]
    change run2ClockGuard ({ d with processes := d.processes.push loud } : Design2) = .ok ()
    have hany :
        ((d.processes.push loud).toList.any fun p =>
          match p with
          | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
          | _ => false) =
        d.processes.toList.any (fun p =>
          match p with
          | .unsupported svKind _ => svKind.startsWith "SignalEventControl:"
          | _ => false) := by
      simp [loud]
    simpa [run2ClockGuard, run2ClockNames, Array.toList_push,
      List.filterMap_append, hfilter, loud] using h
end LeanModels.Sv
