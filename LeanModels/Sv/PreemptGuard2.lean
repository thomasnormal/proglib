import LeanModels.Sv.CombAliasCore

/-!
# The preemption profile guard

`Sem2` deliberately executes one ready process activation to completion.  IEEE
1800-2023 §4.7 also permits a simulator to suspend a process while evaluating
a statement.  This module supplies the conservative route boundary for that
freedom: a design is admitted only when a process cannot expose a partial
write to another process.  A single continuous assignment and an edge process
whose body is NBA-only publish their writes after their evaluation, so they do
not expose an intermediate value; conflicts involving a blocking or
multi-write body are reported loudly.  Designs outside the condition are
reported loudly; this does not pretend to implement the missing scheduler
choice point.

The guard is beside `name.sem`, like the clock and alias guards.  The route
entry points use it by default; the low-level evaluators remain source-shaped
so proof statements can still name their exact AST and the route can refuse
before execution.
-/

namespace LeanModels.Sv

open CombGuard

/-! ## Access summaries -/

mutual
  /-- Reads of one procedural statement, including conditions and case labels. -/
  def Stmt2.preemptReads (wd : String → Option Nat) : Stmt2 → List BWin
    | .blockingAssign t e | .nbaAssign t e => e.rdW wd ++ t.rdW wd
    | .ifStmt c t e =>
        c.rdW wd ++ t.preemptReads wd ++ Stmt2.optPreemptReads wd e
    | .block ss => Stmt2.listPreemptReads wd ss.toList
    | .caseStmt subj items dflt _ _ =>
        subj.rdW wd ++ CaseItem2.listPreemptReads wd items.toList ++
          Stmt2.optPreemptReads wd dflt
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt2.optPreemptReads (wd : String → Option Nat) : Option Stmt2 → List BWin
    | none => []
    | some s => s.preemptReads wd
    termination_by structural o => o

  def Stmt2.listPreemptReads (wd : String → Option Nat) : List Stmt2 → List BWin
    | [] => []
    | s :: ss => s.preemptReads wd ++ Stmt2.listPreemptReads wd ss
    termination_by structural ss => ss

  def CaseItem2.preemptReads (wd : String → Option Nat) : CaseItem2 → List BWin
    | .mk pats body =>
        pats.toList.flatMap (Expr2.rdW wd) ++ body.preemptReads wd
    termination_by structural it => it

  def CaseItem2.listPreemptReads (wd : String → Option Nat) : List CaseItem2 → List BWin
    | [] => []
    | it :: rest => it.preemptReads wd ++ CaseItem2.listPreemptReads wd rest
    termination_by structural its => its
end

abbrev ProcessAccess := List BWin × List BWin

/-! Compatibility access summaries used by the source-shaped memory adapters.
    The route-specific memory order checks retain their own access rule, while
    the notebook and M0 preemption guards use `PreemptSummary` below. -/
def Process2.preemptAccess (wd : String → Option Nat) : Process2 → ProcessAccess
  | .assign t e => (e.rdW wd ++ t.rdW wd, t.mayW wd)
  | .alwaysComb b | .alwaysFF _ b | .alwaysPlain _ b | .alwaysFFR _ _ b _ =>
      (b.preemptReads wd, b.mayW wd)
  | .unsupported _ _ => ([], [])

def ProcessAccess.conflicts (a b : ProcessAccess) : Bool :=
  touches a.2 b.1 || touches b.2 a.1 || touches a.2 b.2

def firstPreemptConflict (ps : List ProcessAccess) (i : Nat) : Option (Nat × Nat) :=
  match ps with
  | [] => none
  | a :: rest =>
      match rest.findIdx? (fun b => a.conflicts b) with
      | some j => some (i, i + j + 1)
      | none => firstPreemptConflict rest (i + 1)

structure PreemptSummary where
  reactive : Bool
  writes : List String
  reads : List BWin
  /-- A plain edge process with blocking writes can expose each write while it
      is suspended.  This is tracked separately from the reactive multi-write
      footprint used for `always_comb`. -/
  plainBlocking : Bool

mutual
  /-- Blocking writes only, matching canonical E's §4.7 footprint rule. -/
  def Stmt2.preemptBlockingWrites : Stmt2 → List String
    | .blockingAssign t _ => [t.name]
    | .nbaAssign _ _ => []
    | .ifStmt _ t e => t.preemptBlockingWrites ++ Stmt2.optPreemptBlockingWrites e
    | .block ss => Stmt2.listPreemptBlockingWrites ss.toList
    | .caseStmt _ items dflt _ _ =>
        CaseItem2.listPreemptBlockingWrites items.toList ++
          Stmt2.optPreemptBlockingWrites dflt
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt2.optPreemptBlockingWrites : Option Stmt2 → List String
    | none => []
    | some s => s.preemptBlockingWrites
    termination_by structural o => o

  def Stmt2.listPreemptBlockingWrites : List Stmt2 → List String
    | [] => []
    | s :: rest => s.preemptBlockingWrites ++ Stmt2.listPreemptBlockingWrites rest
    termination_by structural ss => ss

  def CaseItem2.listPreemptBlockingWrites : List CaseItem2 → List String
    | [] => []
    | .mk _ body :: rest =>
        body.preemptBlockingWrites ++ CaseItem2.listPreemptBlockingWrites rest
    termination_by structural items => items
end

def preemptTouches (writes : List String) (reads : List BWin) : Bool :=
  writes.any fun name => reads.any fun w => w.1 == name

def preemptWriteOverlap (left right : List String) : Bool :=
  left.any fun name => right.any fun other => name == other

def preemptPair (p q : PreemptSummary) : Bool :=
  let pExposes := p.reactive && p.writes.length > 1
  let qExposes := q.reactive && q.writes.length > 1
  let pPlainExposes := p.plainBlocking && !p.writes.isEmpty
  let qPlainExposes := q.plainBlocking && !q.writes.isEmpty
  let plainConflict :=
    (pPlainExposes &&
      (preemptTouches p.writes q.reads || preemptWriteOverlap p.writes q.writes)) ||
    (qPlainExposes &&
      (preemptTouches q.writes p.reads || preemptWriteOverlap q.writes p.writes))
  (pExposes && preemptTouches p.writes q.reads) ||
    (qExposes && preemptTouches q.writes p.reads) || plainConflict

def firstPreemptUnsafeSummary (ps : List PreemptSummary) (i : Nat) : Option (Nat × Nat) :=
  match ps with
  | [] => none
  | p :: rest =>
      match rest.findIdx? (preemptPair p) with
      | some j => some (i, i + j + 1)
      | none => firstPreemptUnsafeSummary rest (i + 1)

/-! Legacy memory adapters retain their atomic-access guard.  The notebook and
    M0 routes do not use this function. -/
def firstPreemptUnsafe
    (ps : List (Bool × ProcessAccess)) (i : Nat) : Option (Nat × Nat) :=
  match ps with
  | [] => none
  | (atomicA, a) :: rest =>
      match rest.findIdx? (fun (atomicB, b) =>
        (!atomicA || !atomicB) && a.conflicts b) with
      | some j => some (i, i + j + 1)
      | none => firstPreemptUnsafe rest (i + 1)

def Process2.preemptSummary (wd : String → Option Nat) : Process2 → PreemptSummary
  | .alwaysComb body =>
      { reactive := true, writes := body.preemptBlockingWrites,
        reads := body.preemptReads wd, plainBlocking := false }
  | .alwaysFF _ body | .alwaysFFR _ _ body _ =>
      { reactive := false, writes := [], reads := body.preemptReads wd,
        plainBlocking := false }
  | .alwaysPlain _ body =>
      { reactive := false, writes := body.preemptBlockingWrites,
        reads := body.preemptReads wd, plainBlocking := true }
  | .assign _ value =>
      { reactive := false, writes := [], reads := value.rdW wd, plainBlocking := false }
  | .unsupported _ _ => { reactive := false, writes := [], reads := [], plainBlocking := false }

/-- The first refusal for the preemptive profile, if any. -/
def Design2.preemptionReport (m : Design2) : Option (String × String) :=
  let wd := m.combWd
  match firstPreemptUnsafeSummary (m.processes.toList.map (Process2.preemptSummary wd)) 0 with
  | none => none
  | some (i, j) =>
      some ("Schedule:preemptive",
        s!"processes {i} and {j} may observe an intermediate blocking write under IEEE 1800-2023 §4.7; the preemptive profile requires the same multi-write footprint rule as canonical E")

/-- Turn a preemption-profile violation into the normal loud process node. -/
def Design2.preemptionGuard (m : Design2) : Design2 :=
  match m.preemptionReport with
  | none => m
  | some (kind, msg) =>
      { m with processes := m.processes.push (.unsupported kind msg) }

def Design2.preemptionAdmits (m : Design2) : Bool := m.preemptionReport.isNone

/-! ## The M0/E route

The M0 AST has no selects, so its access walk is deliberately smaller than
the semantic-tier one.  It is still bit-window based: a whole identifier is a
window at the instantiated declaration width, and a missing declaration is
left empty so the normal interpreter can report its own loud name error. -/

def Design.preemptWd (d : Design) (n : String) : Option Nat :=
  (d.decls.toList.map fun dc => (dc.name, dc.width)).lookup n

def preemptWhole (wd : String → Option Nat) (n : String) : List BWin :=
  match wd n with
  | some w => [(n, 0, w)]
  | none => []

mutual
  def Expr.preemptReads (wd : String → Option Nat) : Expr → List BWin
    | .lit _ | .unsupported _ _ => []
    | .ident n => preemptWhole wd n
    | .unary _ a | .reduce _ a | .resizeSigned _ a | .squash2 a =>
        a.preemptReads wd
    | .binary _ a b => a.preemptReads wd ++ b.preemptReads wd
    | .ternary c a b => c.preemptReads wd ++ a.preemptReads wd ++ b.preemptReads wd
    | .concat parts => Expr.listPreemptReads wd parts.toList
    termination_by structural e => e

  def Expr.listPreemptReads (wd : String → Option Nat) : List Expr → List BWin
    | [] => []
    | e :: rest => e.preemptReads wd ++ Expr.listPreemptReads wd rest
    termination_by structural es => es

  def Stmt.preemptReads (wd : String → Option Nat) : Stmt → List BWin
    | .blockingAssign t e | .nbaAssign t e =>
        e.preemptReads wd ++ preemptWhole wd t
    | .ifStmt c t e =>
        c.preemptReads wd ++ t.preemptReads wd ++ Stmt.optPreemptReads wd e
    | .block ss => Stmt.listPreemptReads wd ss.toList
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt.optPreemptReads (wd : String → Option Nat) : Option Stmt → List BWin
    | none => []
    | some s => s.preemptReads wd
    termination_by structural o => o

  def Stmt.listPreemptReads (wd : String → Option Nat) : List Stmt → List BWin
    | [] => []
    | s :: rest => s.preemptReads wd ++ Stmt.listPreemptReads wd rest
    termination_by structural ss => ss
end

mutual
  def Stmt.preemptBlockingWrites : Stmt → List String
    | .blockingAssign t _ => [t]
    | .nbaAssign _ _ => []
    | .ifStmt _ t e => t.preemptBlockingWrites ++ Stmt.optPreemptBlockingWrites e
    | .block ss => Stmt.listPreemptBlockingWrites ss.toList
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt.optPreemptBlockingWrites : Option Stmt → List String
    | none => []
    | some s => s.preemptBlockingWrites
    termination_by structural o => o

  def Stmt.listPreemptBlockingWrites : List Stmt → List String
    | [] => []
    | s :: rest => s.preemptBlockingWrites ++ Stmt.listPreemptBlockingWrites rest
    termination_by structural ss => ss
end

def Process.preemptSummary (wd : String → Option Nat) : Process → PreemptSummary
  | .alwaysComb body =>
      { reactive := true, writes := body.preemptBlockingWrites,
        reads := body.preemptReads wd, plainBlocking := false }
  | .alwaysFF _ body =>
      { reactive := false, writes := [], reads := body.preemptReads wd,
        plainBlocking := false }
  | .alwaysPlain _ body =>
      { reactive := false, writes := body.preemptBlockingWrites,
        reads := body.preemptReads wd, plainBlocking := true }
  | .assign _ value =>
      { reactive := false, writes := [], reads := value.preemptReads wd, plainBlocking := false }
  | .primitive _ _ left right =>
      { reactive := false, writes := [], reads := left.preemptReads wd ++ right.preemptReads wd,
        plainBlocking := false }
  | .primitiveMany _ _ inputs =>
      { reactive := false, writes := [],
        reads := inputs.toList.flatMap (fun input => input.preemptReads wd),
        plainBlocking := false }
  | .unsupported _ _ => { reactive := false, writes := [], reads := [], plainBlocking := false }

/-! The legacy `sv-0.1` route predates `Stmt2` and therefore cannot call the
    canonical bit-window guard directly.  Keep the same conservative
    read-before-write rule on its source-shaped AST.  This walk has no
    lowering step and deliberately has no environment shortcut: the M0
    envelope contains neither loops nor indexed targets, so every path in
    this AST is checked. -/

def legacySelfReadNames (wd : String → Option Nat) (e : Expr) : List String :=
  (e.preemptReads wd).map (fun w => w.1)

def legacySelfReadViolation (M A R : List String) : Option String :=
  R.find? (fun name => A.contains name && !M.contains name)

mutual
  def Stmt.legacySelfMayW : Stmt → List String
    | .blockingAssign target _ | .nbaAssign target _ => [target]
    | .ifStmt _ yes no => yes.legacySelfMayW ++ Stmt.optLegacySelfMayW no
    | .block body => Stmt.listLegacySelfMayW body.toList
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt.optLegacySelfMayW : Option Stmt → List String
    | none => []
    | some s => s.legacySelfMayW
    termination_by structural o => o

  def Stmt.listLegacySelfMayW : List Stmt → List String
    | [] => []
    | s :: rest => s.legacySelfMayW ++ Stmt.listLegacySelfMayW rest
    termination_by structural ss => ss

  def Stmt.legacySelfMustW : Stmt → List String
    | .blockingAssign target _ => [target]
    | .nbaAssign _ _ => []
    | .ifStmt _ yes no =>
        match no with
        | none => []
        | some s => (yes.legacySelfMustW.filter (fun n => s.legacySelfMustW.contains n))
    | .block body => Stmt.listLegacySelfMustW body.toList
    | .unsupported _ _ => []
    termination_by structural s => s

  def Stmt.listLegacySelfMustW : List Stmt → List String
    | [] => []
    | s :: rest => s.legacySelfMustW ++ Stmt.listLegacySelfMustW rest
    termination_by structural ss => ss
end

mutual
  def Stmt.legacySelfViol (wd : String → Option Nat) (M A : List String) : Stmt → Option String
    | .blockingAssign target value =>
        legacySelfReadViolation M (target :: A) (legacySelfReadNames wd value)
    | .nbaAssign _ value => legacySelfReadViolation M A (legacySelfReadNames wd value)
    | .ifStmt cond yes no =>
        legacySelfReadViolation M (yes.legacySelfMayW ++ Stmt.optLegacySelfMayW no ++ A)
            (legacySelfReadNames wd cond) <|>
          yes.legacySelfViol wd M A <|> Stmt.optLegacySelfViol wd M A no
    | .block body => Stmt.listLegacySelfViol wd M A body.toList
    | .unsupported _ _ => none
    termination_by structural s => s

  def Stmt.optLegacySelfViol (wd : String → Option Nat) (M A : List String) : Option Stmt → Option String
    | none => none
    | some s => s.legacySelfViol wd M A
    termination_by structural o => o

  def Stmt.listLegacySelfViol (wd : String → Option Nat) (M A : List String) :
      List Stmt → Option String
    | [] => none
    | s :: rest =>
        s.legacySelfViol wd M (Stmt.listLegacySelfMayW rest ++ A) <|>
          Stmt.listLegacySelfViol wd (M ++ s.legacySelfMustW) A rest
    termination_by structural ss => ss
end

def Design.legacySelfReadReport (d : Design) : Option String :=
  let wd := d.preemptWd
  d.processes.toList.findSome? fun p =>
    match p with
    | .alwaysComb body => body.legacySelfViol wd [] []
    | _ => none

def Design.preemptionReport (d : Design) : Option (String × String) :=
  let wd := d.preemptWd
  match d.legacySelfReadReport with
  | some name =>
      some ("AlwaysComb:self-read",
        s!"always_comb reads '{name}' before writing it on a path through its body; IEEE 1800-2023 §9.2.2.2.1 excludes written variables from the implicit sensitivity list, so the legacy route refuses the simulator-dependent value")
  | none =>
      match firstPreemptUnsafeSummary (d.processes.toList.map (Process.preemptSummary wd)) 0 with
      | none => none
      | some (i, j) =>
          some ("Schedule:preemptive",
            s!"processes {i} and {j} may observe an intermediate write under IEEE 1800-2023 §4.7; the default route requires disjoint partial-write windows")

def Design.preemptionAdmits (d : Design) : Bool := d.preemptionReport.isNone

/-! ## Small source-shaped guards -/

private def indep : Design2 :=
  { name := "preempt_indep"
    decls := #[
      { name := "a", width := 1, isInput := true },
      { name := "b", width := 1, isInput := true },
      { name := "q", width := 1, isOutput := true },
      { name := "r", width := 1, isOutput := true }]
    processes := #[
      .alwaysFF "clk" (.nbaAssign (.ident "q") (.ident "a")),
      .alwaysFF "clk" (.nbaAssign (.ident "r") (.ident "b"))] }

private def dep : Design2 :=
  { indep with
    name := "preempt_dep"
    processes := #[
      .alwaysComb (.block #[
        .blockingAssign (.ident "q") (.ident "a"),
        .blockingAssign (.ident "r") (.ident "b")]),
      .alwaysFF "clk" (.nbaAssign (.ident "r") (.ident "q"))] }

private def safeNba : Design2 :=
  { indep with
    name := "preempt_safe_nba"
    processes := #[
      .alwaysFF "clk" (.nbaAssign (.ident "q") (.ident "a")),
      .alwaysFF "clk" (.nbaAssign (.ident "r") (.ident "q"))] }

private def safeCombRead : Design :=
  { name := "preempt_safe_comb_read"
    decls := #[
      { name := "a", width := 1, isInput := true },
      { name := "r", width := 1 },
      { name := "y", width := 1, isOutput := true }]
    processes := #[.alwaysComb (.blockingAssign "y" (.ident "r"))] }

private def safeCombEdge : Design2 :=
  { indep with
    name := "preempt_safe_comb_edge"
    processes := #[
      .alwaysComb (.blockingAssign (.ident "q") (.ident "a")),
      .alwaysFF "clk" (.nbaAssign (.ident "r") (.ident "q"))] }

private def plainRace : Design :=
  { name := "preempt_plain_race"
    decls := #[
      { name := "clk", width := 1, isInput := true },
      { name := "a", width := 8, init := some (.ofNat 8 1) },
      { name := "b", width := 8, init := some (.ofNat 8 2) }]
    processes := #[
      .alwaysPlain "clk" (.blockingAssign "a" (.ident "b")),
      .alwaysPlain "clk" (.blockingAssign "b" (.ident "a"))] }


#guard indep.preemptionReport == none
#guard safeNba.preemptionReport == none
#guard dep.preemptionAdmits == false
#guard match dep.preemptionReport with
  | some ("Schedule:preemptive", _) => true
  | _ => false
#guard dep.preemptionGuard.processes.toList.any fun p =>
  match p with | .unsupported "Schedule:preemptive" _ => true | _ => false
#guard safeCombRead.preemptionReport == none
#guard safeCombEdge.preemptionReport == none
#guard match ({ safeCombRead with
    processes := #[.alwaysComb (.blockingAssign "r" (.binary .xor (.ident "r") (.ident "a")))] }).preemptionReport with
  | some ("AlwaysComb:self-read", _) => true
  | _ => false
#guard match ({ safeCombRead with
    processes := #[.alwaysComb (.ifStmt (.ident "a")
      (.blockingAssign "r" (.ident "a"))
      (some (.blockingAssign "r" (.ident "a"))))] }).preemptionReport with
  | none => true
  | _ => false
#guard match ({ safeCombRead with
    processes := #[.alwaysComb (.block #[(.ifStmt (.ident "a")
      (.blockingAssign "r" (.ident "a"))
      (some (.blockingAssign "r" (.ident "a")))),
      (.blockingAssign "y" (.ident "r"))])] }).preemptionReport with
  | none => true
  | _ => false
#guard match ({ safeCombRead with
    processes := #[.alwaysComb (.ifStmt (.ident "a")
      (.blockingAssign "r" (.binary .xor (.ident "r") (.ident "a")))
      (some (.blockingAssign "r" (.ident "a"))))] }).preemptionReport with
  | some ("AlwaysComb:self-read", _) => true
  | _ => false
#guard plainRace.preemptionAdmits == false
#guard match plainRace.preemptionReport with
  | some ("Schedule:preemptive", _) => true
  | _ => false

end LeanModels.Sv
