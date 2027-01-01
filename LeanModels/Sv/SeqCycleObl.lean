import LeanModels.Sv.SeqCycleCompat

/-!
# The obligations of the clocked profile, and the theorems that use them (`LeanModels.Sv.Kernel`)

**Status: derived from the ordinary E route** (part of the clocked tactics' theory, `SeqCycle.lean`).

* `SeqPorts`: the interface of a family member.
* `seqOblI`: the obligations for any number of events, decided: one driver per signal (a memory counts as one signal:
  one writer per memory), the continuous assigns in topological source order on what the route evaluates (`topoC`: a
  compiled expression's identifiers, or for an assign that reads a memory the names `evalV` reads, `readsV`), no
  process writing an input, every event source a one-bit input port, no process reading an event source as data
  (except an edge process its own reset), the edge order irrelevant, no unconverted expression. `seqOblB clk`: their
  single-clock instance (with the clock-specific facts). `SeqDesignI` / `SeqDesign`: the structure judgments
  (instantiation, profile, obligations).
* The theorems that USE the obligations: `settleV_idem` (one settle pass is the fixpoint: no continuous assignment is
  out of date when a slot closes; the route's quiesce loop returns that pass's view, `settleCanonical_seq`),
  `slot_noFollowup` (no process drives an event source, so a slot's first round causes no further event: the route's
  in-slot iteration stops after one round; the frame lemmas `execV_frame`, `edgesV_frame`, `commitNba2_frame`),
  `slotV_eq_slot1V` (the slot is one pass before the edge and one after), `edgesV_order` (every order of the edge
  processes commits to the same views: rule 4).
* **`CoreMemDesign.step_seqI`** (any row, any number of events) and its single-clock corollaries `step_seq`,
  `cycleMV_refines`, `cycle_of_seqProfile`: the refinement theorems, under the obligations: from every coherent state
  with a coherent memory, the route's slots exist, stay coherent, and land exactly on the views the mirror computes.
  The route's slot function is read through `SeqCycleStep.lean` only.
* `SeqProfileI.initialState` (and `SeqProfile.initialState`): under the topological obligation, the route's time-zero
  state on the profile is the canonical quiescent settle of the continuous assigns from the x start
  `CoreMemDesign.initial`; when the view-level pass succeeds it exists and is coherent with a coherent memory, so it
  is one of the run judgment's start states. `initialState_settled` records the same settled view explicitly.
-/

namespace LeanModels.Sv.Kernel

open LeanModels.Sv

set_option autoImplicit false

/-! `compiledAssigns` is a cache attached by `instantiateCoreMemFrom`.
The source process remains authoritative; this alignment predicate lets a
hand proof use one process entry without unfolding the whole cache. -/

def CoreMemDesign.CompiledAssignsAligned (E : CoreMemDesign) : Prop :=
  E.compiledAssigns = E.compileAssigns

theorem CoreMemDesign.compileAssigns_getElem_of_scalar {E : CoreMemDesign} {i : Nat}
    {n : String} {e : PExpr} {w : Nat}
    (halign : E.CompiledAssignsAligned)
    (hp : E.processes[i]? = some (.assign (.ident n) e))
    (hw : E.scalarWidth? n = some w) :
    E.compiledAssigns[i]? = some (some (fitAssignExpr2 E.env E.elems (some w)
      (if E.env.exactLoops then coreMemExactSelect E.env e else e))) := by
  rw [halign]
  simp only [CoreMemDesign.compileAssigns, Array.getElem?_map, hp, Option.map]
  rw [hw]

/-! ## The interface and the obligations -/

/-- The input ports of a canonical-E design with their declared widths, in declaration order. -/
def CoreMemDesign.inputPorts (E : CoreMemDesign) : List (String × Nat) :=
  E.scalar.decls.toList.filterMap fun dc => if dc.isInput then some (dc.name, dc.width) else none

/-- The output ports of a canonical-E design with their declared widths, in declaration order. -/
def CoreMemDesign.outputPorts (E : CoreMemDesign) : List (String × Nat) :=
  E.scalar.decls.toList.filterMap fun dc => if dc.isOutput then some (dc.name, dc.width) else none

/-- **The interface of a family member**: it instantiates, with these ports. -/
def SeqPorts (r : Res CoreMemDesign) (ins outs : List (String × Nat)) : Prop :=
  ∃ E, r = .ok E ∧ E.inputPorts = ins ∧ E.outputPorts = outs

mutual

/-- The signal names an expression reads (identifiers and select bases). -/
def _root_.LeanModels.Sv.PExpr.sigNames : PExpr → List String
  | .ident n => [n]
  | .arrayElem n is => n :: PExpr.sigNamesList is
  | .arrayPart n is _ a b => n :: (PExpr.sigNamesList is ++ PExpr.sigNames a ++ PExpr.sigNames b)
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a | .sysCall _ a | .reduce _ a | .cast _ a =>
      PExpr.sigNames a
  | .binary _ a b | .bitSel a b | .repl a b => PExpr.sigNames a ++ PExpr.sigNames b
  | .aggregateMember base path => base :: PExpr.sigNamesPath path
  | .packageAggElem _ _ index => PExpr.sigNames index
  | .ternary c a b | .partSel c a b => PExpr.sigNames c ++ PExpr.sigNames a ++ PExpr.sigNames b
  | .concat xs | .functionCall _ xs => PExpr.sigNamesList xs
  | .lit _ | .paramRef _ _ | .genvarRef _ | .enumRef _ _ _ | .int _ | .fill _ | .typeBits _ _ | .unsupported _ _ => []

/-- `sigNames` of a list. -/
def _root_.LeanModels.Sv.PExpr.sigNamesList : List PExpr → List String
  | [] => []
  | x :: xs => PExpr.sigNames x ++ PExpr.sigNamesList xs

def _root_.LeanModels.Sv.PExpr.sigNamesOpt : Option PExpr → List String
  | none => []
  | some e => PExpr.sigNames e

def _root_.LeanModels.Sv.PExpr.sigNamesPath :
    List (Option String × Option PExpr) → List String
  | [] => []
  | (_, index) :: rest => PExpr.sigNamesOpt index ++ PExpr.sigNamesPath rest

end

/-! Aggregate selectors retain both the aggregate base and every signal read by
their parser-native index expressions in the clocked obligation read set. -/
#guard PExpr.sigNames (.aggregateMember "state"
    [(some "value", none), (none, some (.ident "sel_i"))]) == ["state", "sel_i"]

mutual

/-- The signal a write target writes (its base name; every leaf of a concatenation). -/
def _root_.LeanModels.Sv.PLhs.baseNames : PLhs → List String
  | .ident n => [n]
  | .bitSel n _ => [n]
  | .partSel n _ _ => [n]
  | .arrayElem n _ => [n]
  | .arrayPart n _ _ _ _ => [n]
  | .arrayBitSel n _ _ => [n]
  | .aggregateMember n _ => [n]
  | .concat parts => PLhs.baseNamesList parts

/-- `baseNames` of a list. -/
def _root_.LeanModels.Sv.PLhs.baseNamesList : List PLhs → List String
  | [] => []
  | p :: ps => PLhs.baseNames p ++ PLhs.baseNamesList ps

end

mutual

/-- The names a target's index expressions read. -/
def _root_.LeanModels.Sv.PLhs.indexNames : PLhs → List String
  | .ident _ => []
  | .bitSel _ i => PExpr.sigNames i
  | .partSel _ a b => PExpr.sigNames a ++ PExpr.sigNames b
  | .arrayElem _ is => PExpr.sigNamesList is
  | .arrayPart _ is _ a b => PExpr.sigNamesList is ++ PExpr.sigNames a ++ PExpr.sigNames b
  | .arrayBitSel _ is bit => PExpr.sigNamesList is ++ PExpr.sigNames bit
  | .aggregateMember _ path => path.foldl (fun acc step =>
      match step.2 with | some e => acc ++ PExpr.sigNames e | none => acc) []
  | .concat parts => PLhs.indexNamesList parts

/-- `indexNames` of a list. -/
def _root_.LeanModels.Sv.PLhs.indexNamesList : List PLhs → List String
  | [] => []
  | p :: ps => PLhs.indexNames p ++ PLhs.indexNamesList ps

end

mutual

/-- The signals an edge body writes, blocking or nonblocking (base names); a `for` loop writes what its body writes. -/
def _root_.LeanModels.Sv.PStmt.writes : PStmt → List String
  | .nbaAssign t _ => [t]
  | .blockingAssign t _ => [t]
  | .nbaAssignL t _ => PLhs.baseNames t
  | .blockingAssignL t _ => PLhs.baseNames t
  | .ifStmt _ y n => PStmt.writes y ++ PStmt.optWrites n
  | .block body => PStmt.listWrites body
  | .caseStmt _ items d _ _ => PStmt.itemsWrites items ++ PStmt.optWrites d
  | .forLoop _ _ _ _ body => PStmt.writes body
  | _ => []
termination_by structural s => s

/-- `writes` of an optional statement. -/
def _root_.LeanModels.Sv.PStmt.optWrites : Option PStmt → List String
  | none => []
  | some s => PStmt.writes s
termination_by structural o => o

/-- `writes` of a list. -/
def _root_.LeanModels.Sv.PStmt.listWrites : List PStmt → List String
  | [] => []
  | s :: ss => PStmt.writes s ++ PStmt.listWrites ss
termination_by structural xs => xs

/-- `writes` of the arms of a `case`. -/
def _root_.LeanModels.Sv.PStmt.itemsWrites : List (List PExpr × PStmt) → List String
  | [] => []
  | (_, b) :: rest => PStmt.writes b ++ PStmt.itemsWrites rest
termination_by structural xs => xs

end

mutual

/-- Whether an edge body has a blocking write. -/
def _root_.LeanModels.Sv.PStmt.hasBlocking : PStmt → Bool
  | .blockingAssign _ _ => true
  | .blockingAssignL _ _ => true
  | .ifStmt _ y n => PStmt.hasBlocking y || PStmt.optHasBlocking n
  | .block body => PStmt.listHasBlocking body
  | .caseStmt _ items d _ _ => PStmt.itemsHasBlocking items || PStmt.optHasBlocking d
  | .forLoop _ _ _ _ body => PStmt.hasBlocking body
  | _ => false
termination_by structural s => s

/-- `hasBlocking` of an optional statement. -/
def _root_.LeanModels.Sv.PStmt.optHasBlocking : Option PStmt → Bool
  | none => false
  | some s => PStmt.hasBlocking s
termination_by structural o => o

/-- `hasBlocking` of a list. -/
def _root_.LeanModels.Sv.PStmt.listHasBlocking : List PStmt → Bool
  | [] => false
  | s :: ss => PStmt.hasBlocking s || PStmt.listHasBlocking ss
termination_by structural xs => xs

/-- `hasBlocking` of the arms of a `case`. -/
def _root_.LeanModels.Sv.PStmt.itemsHasBlocking : List (List PExpr × PStmt) → Bool
  | [] => false
  | (_, b) :: rest => PStmt.hasBlocking b || PStmt.itemsHasBlocking rest
termination_by structural xs => xs

end

mutual

/-- The names a body reads: conditions, case subjects and patterns, right-hand sides, target indices. -/
def _root_.LeanModels.Sv.PStmt.readNames : PStmt → List String
  | .nbaAssign _ e | .blockingAssign _ e => PExpr.sigNames e
  | .nbaAssignL t e | .blockingAssignL t e => PLhs.indexNames t ++ PExpr.sigNames e
  | .ifStmt c y n => PExpr.sigNames c ++ PStmt.readNames y ++ PStmt.optReadNames n
  | .block body => PStmt.listReadNames body
  | .caseStmt s items d _ _ => PExpr.sigNames s ++ PStmt.itemsReadNames items ++ PStmt.optReadNames d
  | .forLoop _ init condition step body =>
      PExpr.sigNames init ++ PExpr.sigNames condition ++ PExpr.sigNames step ++ PStmt.readNames body
  | _ => []
termination_by structural s => s

/-- `readNames` of an optional statement. -/
def _root_.LeanModels.Sv.PStmt.optReadNames : Option PStmt → List String
  | none => []
  | some s => PStmt.readNames s
termination_by structural o => o

/-- `readNames` of a list. -/
def _root_.LeanModels.Sv.PStmt.listReadNames : List PStmt → List String
  | [] => []
  | s :: ss => PStmt.readNames s ++ PStmt.listReadNames ss
termination_by structural xs => xs

/-- `readNames` of the arms of a `case`. -/
def _root_.LeanModels.Sv.PStmt.itemsReadNames : List (List PExpr × PStmt) → List String
  | [] => []
  | (ps, b) :: rest => PExpr.sigNamesList ps ++ PStmt.readNames b ++ PStmt.itemsReadNames rest
termination_by structural xs => xs

end

mutual

/-- The kinds of the nodes of an expression that ingestion kept as `unsupported` (not converted). -/
def _root_.LeanModels.Sv.PExpr.unconverted : PExpr → List String
  | .unsupported k _ => [k]
  | .arrayElem _ is => PExpr.unconvertedList is
  | .arrayPart _ is _ a b => PExpr.unconvertedList is ++ PExpr.unconverted a ++ PExpr.unconverted b
  | .unary _ a | .resize _ a | .signedResize _ a | .squash2 _ a | .sysCall _ a | .reduce _ a | .cast _ a =>
      PExpr.unconverted a
  | .binary _ a b | .bitSel a b | .repl a b => PExpr.unconverted a ++ PExpr.unconverted b
  | .ternary c a b | .partSel c a b => PExpr.unconverted c ++ PExpr.unconverted a ++ PExpr.unconverted b
  | .concat xs | .functionCall _ xs => PExpr.unconvertedList xs
  | .aggregateMember .. => []
  | .packageAggElem _ _ index => PExpr.unconverted index
  | .ident _ | .lit _ | .paramRef _ _ | .genvarRef _ | .enumRef _ _ _ | .int _ | .fill _ | .typeBits _ _ => []

/-- `unconverted` of a list. -/
def _root_.LeanModels.Sv.PExpr.unconvertedList : List PExpr → List String
  | [] => []
  | x :: xs => PExpr.unconverted x ++ PExpr.unconvertedList xs

end

mutual

/-- The unconverted expression nodes of a body (conditions, case subjects and patterns, right-hand sides). -/
def _root_.LeanModels.Sv.PStmt.unconverted : PStmt → List String
  | .nbaAssign _ e | .blockingAssign _ e | .nbaAssignL _ e | .blockingAssignL _ e => PExpr.unconverted e
  | .ifStmt c y n => PExpr.unconverted c ++ PStmt.unconverted y ++ PStmt.optUnconverted n
  | .block body => PStmt.listUnconverted body
  | .caseStmt s items d _ _ => PExpr.unconverted s ++ PStmt.itemsUnconverted items ++ PStmt.optUnconverted d
  | .forLoop _ init condition step body =>
      PExpr.unconverted init ++ PExpr.unconverted condition ++ PExpr.unconverted step ++ PStmt.unconverted body
  | _ => []
termination_by structural s => s

/-- `unconverted` of an optional statement. -/
def _root_.LeanModels.Sv.PStmt.optUnconverted : Option PStmt → List String
  | none => []
  | some s => PStmt.unconverted s
termination_by structural o => o

/-- `unconverted` of a list. -/
def _root_.LeanModels.Sv.PStmt.listUnconverted : List PStmt → List String
  | [] => []
  | s :: ss => PStmt.unconverted s ++ PStmt.listUnconverted ss
termination_by structural xs => xs

/-- `unconverted` of the arms of a `case`. -/
def _root_.LeanModels.Sv.PStmt.itemsUnconverted : List (List PExpr × PStmt) → List String
  | [] => []
  | (ps, b) :: rest => PExpr.unconvertedList ps ++ PStmt.unconverted b ++ PStmt.itemsUnconverted rest
termination_by structural xs => xs

end

/-- The unconverted expression nodes of a process. -/
def CoreMemProc.unconverted : CoreMemProc → List String
  | .assign _ v => PExpr.unconverted v
  | .edge f => f.body.unconverted
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.unconverted
      | none => []
  | .unsupported _ text => [text]
  | _ => []

/-- The names a process drives. -/
def CoreMemProc.targets : CoreMemProc → List String
  | .assign (.ident n) _ => [n]
  | .edge f => f.body.writes.eraseDups
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.writes.eraseDups
      | none => []
  | _ => []

/-- The names a process reads. -/
def CoreMemProc.reads : CoreMemProc → List String
  | .assign _ v => PExpr.sigNames v
  | .edge f => f.body.readNames
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.readNames
      | none => []
  | _ => []

/-- The asynchronous reset of an edge process, when it has one. -/
def CoreMemProc.reset? : CoreMemProc → Option String
  | .edge f => f.reset
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.reset
      | none => none
  | _ => none

/-- Whether a process is an edge process with a blocking write. -/
def CoreMemProc.blocking : CoreMemProc → Bool
  | .edge f => f.body.hasBlocking
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.hasBlocking
      | none => false
  | _ => false

/-- Whether a process is an edge process (a plain `always` on one clock edge is one, `CoreMemProc.edge?`). -/
def CoreMemProc.isEdge : CoreMemProc → Bool
  | .edge _ => true
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some _ => true
      | none => false
  | _ => false

/-- The names an edge process drives. -/
theorem CoreMemProc.targets_of_edge? {p : CoreMemProc} {f : CoreMemEdge} (h : p.edge? = some f) :
    p.targets = f.body.writes.eraseDups := by
  cases p with
  | edge g =>
      simp only [CoreMemProc.edge?, Option.some.injEq] at h
      subst h
      rfl
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemProc.targets, h]
  | _ => exact absurd h (by simp [CoreMemProc.edge?])

theorem CoreMemProc.isEdge_of_edge? {p : CoreMemProc} {f : CoreMemEdge} (h : p.edge? = some f) :
    p.isEdge = true := by
  cases p with
  | edge g => rfl
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemProc.isEdge, h]
  | _ => exact absurd h (by simp [CoreMemProc.edge?])

theorem CoreMemProc.isEdge_of_none {p : CoreMemProc} (h : p.edge? = none) : p.isEdge = false := by
  cases p with
  | edge g => exact absurd h (by simp [CoreMemProc.edge?])
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemProc.isEdge, h]
  | _ => rfl

/-- The targets of the continuous assigns of a list. -/
def assignTargets (ps : List CoreMemProc) : List String :=
  ps.flatMap fun p => match p with
    | .assign (.ident n) _ => [n]
    | _ => []

/-! A dynamic select of an unpacked net array may resolve to any elaborated
 element.  The read set therefore includes every retained net element.  This
 is deliberately an over-approximation of the view reads and keeps the
 congruence theorem independent of a particular runtime index. -/
def CoreMemDesign.netArrayElemReads (E : CoreMemDesign) (name : String) : List String :=
  E.scalar.decls.toList.filterMap fun dc =>
    if dc.isNet && dc.name.startsWith s!"{name}[" then some dc.name else none

theorem CoreMemDesign.evalNetArrayElemV_congr
    {E : CoreMemDesign} {v v' : SvState} {name : String} {iv : LVec}
    (h : ∀ x ∈ E.netArrayElemReads name, SvState.lookup v x = SvState.lookup v' x) :
    E.evalNetArrayElemV v name iv = E.evalNetArrayElemV v' name iv := by
  unfold CoreMemDesign.evalNetArrayElemV
  cases hi : iv.toInt? with
  | none => rfl
  | some k =>
      simp only [hi]
      cases hx : E.scalar.resolve s!"{name}[{k}]" with
      | none => rfl
      | some x =>
          cases hd : E.scalar.declOf x with
          | none => simp [hx, hd]
          | some dc =>
              simp only [hd]
              split
              · rename_i hnet
                have heq : SvState.lookup v s!"{name}[{k}]" =
                    SvState.lookup v' s!"{name}[{k}]" := by
                  apply h
                  unfold CoreMemDesign.netArrayElemReads
                  apply List.mem_filterMap.mpr
                  obtain ⟨dc', hdc', hname, hmem, -⟩ := Elab.resolve_some hx
                  have : dc' = dc := by
                    symm
                    simpa [hd] using hdc'
                  subst dc'
                  refine ⟨dc, hmem, ?_⟩
                  simp [hnet, hname]
                rw [heq]
              · rfl

/-! ## The names the route's evaluator reads -/

mutual

/-- The names `evalIdxV` reads on the view. -/
def CoreMemDesign.readsIdxV (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat)) (e : PExpr) :
    List String :=
  match evalInt env e with
  | .ok _ => []
  | .error _ => E.readsV env elems none e
termination_by 2 * sizeOf e + 1

def CoreMemDesign.readsIdxListV (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat)) :
    List PExpr → List String
  | [] => []
  | e :: es => E.readsIdxV env elems e ++ E.readsIdxListV env elems es
termination_by es => 2 * sizeOf es + 1

/-- **The names `evalV` reads on the view**, arm by arm: a compiled scalar subexpression reads its compiled
identifiers, a memory element read reads its index (the memory view is not a name). -/
def CoreMemDesign.readsV (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat)) (ctx : Option Nat) :
    PExpr → List String
  | e@(.arrayElem name [index]) =>
      match E.memDecl? name with
      | some _ => E.readsIdxV env elems index
      | none =>
          match E.netArrayElemWidth? name with
          | some _ => E.readsIdxV env elems index ++ E.netArrayElemReads name
          | none => (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.arrayElem name indices) =>
      match E.memDecl? name with
      | some _ => E.readsIdxListV env elems indices
      | none => (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.arrayPart _ _ _ _ _) => (instExpr2 env (E.widthsOf elems) ctx e).idents
  | .aggregateMember .. => []
  | e@(.bitSel base index) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems none base ++ E.readsIdxV env elems index
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.functionCall name args) =>
      let base :=
        if LeanModels.Sv.PExpr.hasMemoryReadList args || coreMemHasFlatCellReadList E args then
          E.readsListV env elems args
        else (instExpr2 env (E.widthsOf elems) ctx e).idents
      match name, args with
      | n, [.int _, operand] =>
          if n == sizeCastName then
            match E.sizeCastOperandType? env elems operand with
            | some (operandWidth, _) => base ++ E.readsV env elems (some operandWidth) operand
            | none => base
          else base
      | _, _ => base
  | e@(.unary _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems ctx a
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.binary _ a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems ctx a ++ E.readsV env elems ctx b
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.ternary c a b) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then
        E.readsV env elems none c ++ E.readsV env elems ctx a ++ E.readsV env elems ctx b
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.concat xs) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsListV env elems xs
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.resize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems ctx a
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.signedResize _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems ctx a
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e@(.squash2 _ a) =>
      if LeanModels.Sv.PExpr.hasMemoryRead e || coreMemHasFlatCellRead E e then E.readsV env elems ctx a
      else (instExpr2 env (E.widthsOf elems) ctx e).idents
  | e => (instExpr2 env (E.widthsOf elems) ctx e).idents
termination_by e => 2 * sizeOf e

/-- `readsV` of a list (the list arm of `evalV`). -/
def CoreMemDesign.readsListV (E : CoreMemDesign) (env : IEnv) (elems : List (String × Nat)) :
    List PExpr → List String
  | [] => []
  | e :: es => E.readsV env elems none e ++ E.readsListV env elems es
termination_by es => 2 * sizeOf es

end

/-- The scalar arm reads only its compiled identifiers. -/
theorem CoreMemDesign.evalScalarV_congr {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {v v' : SvState} {ctx : Option Nat} {e : PExpr}
    (h : ∀ x ∈ (instExpr2 env (E.widthsOf elems) ctx e).idents, SvState.lookup v x = SvState.lookup v' x) :
    E.evalScalarV env elems v ctx e = E.evalScalarV env elems v' ctx e :=
  evalPure2_congr h

/-! In the scalar-only expression fragment, the source-shaped read walker is
 exactly the identifier list of the instantiated expression. -/
theorem CoreMemDesign.readsV_eq_instExpr2_idents_of_pure
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {ctx : Option Nat} {e : PExpr}
    (hmem : LeanModels.Sv.PExpr.hasMemoryRead e = false)
    (hcall : LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hflat : coreMemHasFlatCellRead E e = false) :
    E.readsV env elems ctx e =
      (instExpr2 env (E.widthsOf elems) ctx e).idents := by
  cases e <;> simp_all [CoreMemDesign.readsV, CoreMemDesign.readsIdxV,
    LeanModels.Sv.PExpr.hasMemoryRead, LeanModels.Sv.PExpr.hasFunctionCall,
    instExpr2, Expr2.idents, PExpr.constSigned?]

/-! The same parser-native closure is available at the stateful scalar
 evaluator used by retained combinational statements. -/
theorem CoreMemDesign.evalScalarLocals_congr_readsV_of_pure
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st st' : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    (hmem : LeanModels.Sv.PExpr.hasMemoryRead e = false)
    (hcall : LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hflat : coreMemHasFlatCellRead E e = false)
    (hne : elems ≠ [])
    (h : ∀ x ∈ E.readsV env elems ctx e,
      SvState.lookup (locals ++ E.scalar.view st.scalar) x =
        SvState.lookup (locals ++ E.scalar.view st'.scalar) x) :
    E.evalScalarLocals env elems st ctx locals e =
      E.evalScalarLocals env elems st' ctx locals e := by
  unfold CoreMemDesign.evalScalarLocals
  apply evalPure2_congr
  intro x hx
  have hr : E.readsV env elems ctx e =
      (instExpr2 env (if elems.isEmpty then E.elems else elems) ctx e).idents := by
    simpa [CoreMemDesign.widthsOf, hne] using
      (CoreMemDesign.readsV_eq_instExpr2_idents_of_pure
        (E := E) (env := env) (elems := elems) (ctx := ctx) (e := e) hmem hcall hflat)
  rw [← hr] at hx
  exact h x hx

theorem CoreMemDesign.evalScalarLocals_congr_of_inst_idents
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st st' : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    (h : ∀ x ∈ (instExpr2 env (E.widthsOf elems) ctx e).idents,
      SvState.lookup (locals ++ E.scalar.view st.scalar) x =
        SvState.lookup (locals ++ E.scalar.view st'.scalar) x) :
    E.evalScalarLocals env elems st ctx locals e =
      E.evalScalarLocals env elems st' ctx locals e := by
  unfold CoreMemDesign.evalScalarLocals
  exact evalPure2_congr h

/-! The same parser-native frame applies to the full expression evaluator on
 pure, function-free expressions.  Flat-cell branches recurse through this
 theorem, while the scalar branch uses the identifier-only lemma above. -/
mutual
  theorem CoreMemDesign.evalExprLocals_congr_readsV_of_pure
      {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
      {st st' : CoreMemState} {ctx : Option Nat} {locals : SvState} :
      ∀ (e : PExpr),
      LeanModels.Sv.PExpr.hasMemoryRead e = false →
      LeanModels.Sv.PExpr.hasFunctionCall e = false →
      elems ≠ [] →
      (∀ x ∈ E.readsV env elems ctx e,
        SvState.lookup (locals ++ E.scalar.view st.scalar) x =
          SvState.lookup (locals ++ E.scalar.view st'.scalar) x) →
      E.evalExprLocals env elems st ctx locals e =
        E.evalExprLocals env elems st' ctx locals e
    | .bitSel base index, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hmem
        simp only [PExpr.hasFunctionCall, Bool.or_eq_false_iff] at hcall
        unfold CoreMemDesign.evalExprLocals
        by_cases hf : coreMemHasFlatCellRead E (.bitSel base index)
        · simp [hf, hmem]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure base hmem.1 hcall.1 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
          cases hi : evalInt env index with
          | ok i => simp [CoreMemDesign.evalIndexLocals, hi]
          | error msg =>
              simp only [CoreMemDesign.evalIndexLocals, hi]
              rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure index hmem.2 hcall.2 hne
                (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, CoreMemDesign.readsIdxV, hi, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.bitSel base index) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.bitSel base index) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .bitSel base index)
            (by simpa [PExpr.hasMemoryRead] using hmem)
            (by simpa [PExpr.hasFunctionCall] using hcall) hf0 hne h
    | .unary op a, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead] at hmem
        simp only [PExpr.hasFunctionCall] at hcall
        unfold CoreMemDesign.evalExprLocals
        by_cases hf : coreMemHasFlatCellRead E (.unary op a)
        · simp [hf, hmem]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem hcall hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.unary op a) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.unary op a) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .unary op a)
            hmem hcall hf0 hne h
    | .binary op a b, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hmem
        simp only [PExpr.hasFunctionCall, Bool.or_eq_false_iff] at hcall
        unfold CoreMemDesign.evalExprLocals
        by_cases hf : coreMemHasFlatCellRead E (.binary op a b)
        · simp [hf, hmem]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem.1 hcall.1 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx])),
            CoreMemDesign.evalExprLocals_congr_readsV_of_pure b hmem.2 hcall.2 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.binary op a b) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.binary op a b) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .binary op a b)
            (by simpa [PExpr.hasMemoryRead] using hmem)
            (by simpa [PExpr.hasFunctionCall] using hcall) hf0 hne h
    | .ternary c a b, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hmem
        simp only [PExpr.hasFunctionCall, Bool.or_eq_false_iff] at hcall
        unfold CoreMemDesign.evalExprLocals
        by_cases hf : coreMemHasFlatCellRead E (.ternary c a b)
        · simp [hf, hmem]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure c hmem.1.1 hcall.1.1 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx])),
            CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem.1.2 hcall.1.2 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx])),
            CoreMemDesign.evalExprLocals_congr_readsV_of_pure b hmem.2 hcall.2 hne
            (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.ternary c a b) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.ternary c a b) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .ternary c a b)
            (by simpa [PExpr.hasMemoryRead] using hmem)
            (by simpa [PExpr.hasFunctionCall] using hcall) hf0 hne h
    | .concat xs, hmem, hcall, hne, h => by
        have hm : PExpr.hasMemoryReadList xs = false := by simpa [PExpr.hasMemoryRead] using hmem
        have hc : PExpr.hasFunctionCallList xs = false := by simpa [PExpr.hasFunctionCall] using hcall
        have hallm : ∀ ys : List PExpr, PExpr.hasMemoryReadList ys = false → ∀ e ∈ ys, PExpr.hasMemoryRead e = false := by
          intro ys; induction ys with
          | nil => intro _ e he; simp at he
          | cons y ys ih =>
              intro hh e he; simp only [PExpr.hasMemoryReadList, Bool.or_eq_false_iff] at hh
              simp only [List.mem_cons] at he; rcases he with rfl | he
              · exact hh.1
              · exact ih hh.2 e he
        have hallc : ∀ ys : List PExpr, PExpr.hasFunctionCallList ys = false → ∀ e ∈ ys, PExpr.hasFunctionCall e = false := by
          intro ys; induction ys with
          | nil => intro _ e he; simp at he
          | cons y ys ih =>
              intro hh e he; simp only [PExpr.hasFunctionCallList, Bool.or_eq_false_iff] at hh
              simp only [List.mem_cons] at he; rcases he with rfl | he
              · exact hh.1
              · exact ih hh.2 e he
        have hallm' := hallm xs hm
        have hallc' := hallc xs hc
        unfold CoreMemDesign.evalExprLocals
        by_cases hf : coreMemHasFlatCellRead E (.concat xs)
        · simp [hf, hmem]
          rw [CoreMemDesign.evalMemExprListLocals_congr_readsV_of_pure_list xs hallm' hallc' hne
            (fun x hx => h x (by simp [CoreMemDesign.readsListV, CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.concat xs) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.concat xs) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .concat xs)
            hmem hcall hf0 hne h
    | .resize w a, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead] at hmem; simp only [PExpr.hasFunctionCall] at hcall
        by_cases hf : coreMemHasFlatCellRead E (.resize w a)
        · simp only [CoreMemDesign.evalExprLocals, hf, Bool.or_true, ↓reduceIte]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem hcall hne (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.resize w a) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.resize w a) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .resize w a) hmem hcall hf0 hne h
    | .signedResize w a, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead] at hmem; simp only [PExpr.hasFunctionCall] at hcall
        by_cases hf : coreMemHasFlatCellRead E (.signedResize w a)
        · simp only [CoreMemDesign.evalExprLocals, hf, Bool.or_true, ↓reduceIte]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem hcall hne (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.signedResize w a) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.signedResize w a) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .signedResize w a) hmem hcall hf0 hne h
    | .squash2 w a, hmem, hcall, hne, h => by
        simp only [PExpr.hasMemoryRead] at hmem; simp only [PExpr.hasFunctionCall] at hcall
        by_cases hf : coreMemHasFlatCellRead E (.squash2 w a)
        · simp only [CoreMemDesign.evalExprLocals, hf, Bool.or_true, ↓reduceIte]
          rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure a hmem hcall hne (fun x hx => h x (by simp [CoreMemDesign.readsV, hf, hx]))]
        · have hf0 : coreMemHasFlatCellRead E (.squash2 w a) = false := by simp [hf]
          have hmemE : PExpr.hasMemoryRead (.squash2 w a) = false := by
            simpa [PExpr.hasMemoryRead] using hmem
          simp only [CoreMemDesign.evalExprLocals, hf, hmemE, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte]
          exact CoreMemDesign.evalScalarLocals_congr_readsV_of_pure (e := .squash2 w a) hmem hcall hf0 hne h
    | .functionCall name args, hmem, hcall, hne, h => by simp_all [PExpr.hasFunctionCall]
    | .sysCall fn a, hmem, hcall, hne, h => by simp_all [PExpr.hasFunctionCall]
    | .aggregateMember base path, hmem, hcall, hne, h => by simp_all [PExpr.hasMemoryRead]
    | .packageAggElem pkg name index, hmem, hcall, hne, h => by simp_all [PExpr.hasMemoryRead]
    | .arrayElem name indices, hmem, hcall, hne, h => by simp_all [PExpr.hasMemoryRead]
    | .arrayPart name indices mode a b, hmem, hcall, hne, h => by simp_all [PExpr.hasMemoryRead]
    | .lit x, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .lit x) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .ident x, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .ident x) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .paramRef n pkg, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .paramRef n pkg) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .genvarRef n, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .genvarRef n) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .enumRef p n m, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .enumRef p n m) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .int n, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .int n) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .fill n, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .fill n) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .typeBits a b, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .typeBits a b) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .unsupported a b, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .unsupported a b) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .partSel a b c, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .partSel a b c) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .repl a b, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .repl a b) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .reduce op a, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .reduce op a) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
    | .cast s a, hmem, hcall, hne, h => by
        have hs := CoreMemDesign.evalScalarLocals_congr_of_inst_idents
          (E := E) (env := env) (elems := elems) (st := st) (st' := st')
          (ctx := ctx) (locals := locals) (e := .cast s a) (by
            intro x hx; apply h x
            simpa [CoreMemDesign.readsV, CoreMemDesign.widthsOf, hne] using hx)
        simpa [CoreMemDesign.evalExprLocals] using hs
  theorem CoreMemDesign.evalMemExprListLocals_congr_readsV_of_pure_list
      {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
      {st st' : CoreMemState} {locals : SvState} :
      ∀ (xs : List PExpr),
      (∀ e ∈ xs, PExpr.hasMemoryRead e = false) →
      (∀ e ∈ xs, PExpr.hasFunctionCall e = false) →
      elems ≠ [] →
      (∀ x ∈ E.readsListV env elems xs,
        SvState.lookup (locals ++ E.scalar.view st.scalar) x =
          SvState.lookup (locals ++ E.scalar.view st'.scalar) x) →
      E.evalMemExprListLocals env elems st locals xs =
        E.evalMemExprListLocals env elems st' locals xs
    | [], _, _, _, _ => by simp [CoreMemDesign.evalMemExprListLocals]
    | x :: xs, hm, hc, hne, h => by
        simp only [CoreMemDesign.evalMemExprListLocals]
        rw [CoreMemDesign.evalExprLocals_congr_readsV_of_pure x (hm x (by simp))
          (hc x (by simp)) hne
          (fun y hy => h y (by simp [CoreMemDesign.readsListV, hy])),
          CoreMemDesign.evalMemExprListLocals_congr_readsV_of_pure_list xs
            (fun e he => hm e (by simp [he])) (fun e he => hc e (by simp [he])) hne
            (fun y hy => h y (by simp [CoreMemDesign.readsListV, hy]))]
end


/-! A coherent scalar write is therefore invisible to the full evaluator when
 the parser-native read closure excludes its target. -/
theorem CoreMemDesign.evalExprLocals_setScalarState_of_not_read_pure
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    {n : String} {x : VarId} {v : LVec}
    (hc : E.Coherent st)
    (hx : E.scalar.resolve n = some x)
    (hmem : LeanModels.Sv.PExpr.hasMemoryRead e = false)
    (hcall : LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hne : elems ≠ [])
    (hread : ∀ y ∈ E.readsV env elems ctx e, y ≠ n) :
    E.evalExprLocals env elems st ctx locals e =
      E.evalExprLocals env elems (E.setScalarState st n v) ctx locals e := by
  apply CoreMemDesign.evalExprLocals_congr_readsV_of_pure e hmem hcall hne
  intro y hy
  have hset := (CoreMemDesign.setScalarState_spec hc hx v).1
  rw [hset]
  let lookupAppend : ∀ (a b : SvState) (q : String),
      SvState.lookup (a ++ b) q =
        (SvState.lookup a q).or (SvState.lookup b q) := by
    intro a
    induction a with
    | nil => intro b q; rfl
    | cons kv rest ih =>
        intro b q
        obtain ⟨k, w⟩ := kv
        simp only [List.cons_append, SvState.lookup]
        split
        · rfl
        · simp only [ih]
  rw [lookupAppend, lookupAppend]
  have hny : n ≠ y := Ne.symm (hread y hy)
  by_cases hlocal : SvState.lookup locals y = none
  · simp [hlocal, SvState.lookup_set, hny]
  · simp [hlocal, SvState.lookup_set, hny]

/-! Two coherent scalar writes compose through the same full evaluator frame.
 The state order is explicit, so this does not claim that the writes commute. -/
theorem CoreMemDesign.evalExprLocals_setScalarState_two_of_not_read_pure
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hmem : LeanModels.Sv.PExpr.hasMemoryRead e = false)
    (hcall : LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hne : elems ≠ [])
    (hreadN : ∀ y ∈ E.readsV env elems ctx e, y ≠ n)
    (hreadM : ∀ y ∈ E.readsV env elems ctx e, y ≠ m) :
    E.evalExprLocals env elems st ctx locals e =
      E.evalExprLocals env elems (E.setScalarState (E.setScalarState st n vN) m vM)
        ctx locals e := by
  calc
    E.evalExprLocals env elems st ctx locals e =
        E.evalExprLocals env elems (E.setScalarState st n vN) ctx locals e :=
      CoreMemDesign.evalExprLocals_setScalarState_of_not_read_pure
        hc hxN hmem hcall hne hreadN
    _ = E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st n vN) m vM) ctx locals e :=
      CoreMemDesign.evalExprLocals_setScalarState_of_not_read_pure
        (CoreMemDesign.setScalarState_spec hc hxN vN).2 hxM hmem hcall hne hreadM

/-! The parser-native read frame makes the evaluator result independent of the
 order of two scalar writes that are both outside the expression's read set.
This compares the real stateful evaluator at the two concrete write orders;
it does not identify the updated states themselves. -/
theorem CoreMemDesign.evalExprLocals_setScalarState_two_order_frame
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hmem : LeanModels.Sv.PExpr.hasMemoryRead e = false)
    (hcall : LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hne : elems ≠ [])
    (hreadN : ∀ y ∈ E.readsV env elems ctx e, y ≠ n)
    (hreadM : ∀ y ∈ E.readsV env elems ctx e, y ≠ m) :
    E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st n vN) m vM) ctx locals e =
      E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st m vM) n vN) ctx locals e := by
  calc
    E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st n vN) m vM) ctx locals e =
        E.evalExprLocals env elems st ctx locals e :=
      (CoreMemDesign.evalExprLocals_setScalarState_two_of_not_read_pure
        hc hxN hxM hmem hcall hne hreadN hreadM).symm
    _ = E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st m vM) n vN) ctx locals e :=
      CoreMemDesign.evalExprLocals_setScalarState_two_of_not_read_pure
        hc hxM hxN hmem hcall hne hreadM hreadN

/-! The pair form exposes both evaluator equalities needed by a two-cursor
diamond.  Each expression has its own parser-native read exclusion, while the
underlying write orders remain the actual `setScalarState` calls. -/
theorem CoreMemDesign.evalExprLocals_two_expr_setScalarState_order_frame
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctxN ctxM : Option Nat} {locals : SvState}
    {eN eM : PExpr} {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hmemN : LeanModels.Sv.PExpr.hasMemoryRead eN = false)
    (hcallN : LeanModels.Sv.PExpr.hasFunctionCall eN = false)
    (hmemM : LeanModels.Sv.PExpr.hasMemoryRead eM = false)
    (hcallM : LeanModels.Sv.PExpr.hasFunctionCall eM = false)
    (hne : elems ≠ [])
    (hreadMN : ∀ y ∈ E.readsV env elems ctxM eM, y ≠ n)
    (hreadMM : ∀ y ∈ E.readsV env elems ctxM eM, y ≠ m)
    (hreadNN : ∀ y ∈ E.readsV env elems ctxN eN, y ≠ n)
    (hreadNM : ∀ y ∈ E.readsV env elems ctxN eN, y ≠ m) :
    E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st n vN) m vM) ctxM locals eM =
      E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st m vM) n vN) ctxM locals eM ∧
    E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st n vN) m vM) ctxN locals eN =
      E.evalExprLocals env elems
        (E.setScalarState (E.setScalarState st m vM) n vN) ctxN locals eN := by
  constructor
  · exact CoreMemDesign.evalExprLocals_setScalarState_two_order_frame
      hc hxN hxM hmemM hcallM hne hreadMN hreadMM
  · exact CoreMemDesign.evalExprLocals_setScalarState_two_order_frame
      hc hxN hxM hmemN hcallN hne hreadNN hreadNM

/-! A coherent scalar write changes the materialized view only at its target
 name. -/
theorem CoreMemDesign.setScalarState_view_lookup_of_ne
    {E : CoreMemDesign} {st : CoreMemState} {n y : String}
    {x : VarId} {v : LVec}
    (hc : E.Coherent st)
    (hx : E.scalar.resolve n = some x)
    (hne : n ≠ y) :
    SvState.lookup (E.scalar.view (E.setScalarState st n v).scalar) y =
      SvState.lookup (E.scalar.view st.scalar) y := by
  rw [(CoreMemDesign.setScalarState_spec hc hx v).1]
  exact SvState.lookup_set_ne _ _ hne

/-! The lookup frame composes through two ordered coherent scalar writes. -/
theorem CoreMemDesign.setScalarState_view_lookup_two_of_ne
    {E : CoreMemDesign} {st : CoreMemState} {n m y : String}
    {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hneN : n ≠ y)
    (hneM : m ≠ y) :
    SvState.lookup
        (E.scalar.view (E.setScalarState (E.setScalarState st n vN) m vM).scalar) y =
      SvState.lookup (E.scalar.view st.scalar) y := by
  rw [CoreMemDesign.setScalarState_view_lookup_of_ne
    (CoreMemDesign.setScalarState_spec hc hxN vN).2 hxM hneM]
  exact CoreMemDesign.setScalarState_view_lookup_of_ne hc hxN hneN

/-! The two concrete write orders agree on every parser-native read after the
same local bindings are prepended.  This is the lookup frame consumed by the
stateful expression evaluator. -/
theorem CoreMemDesign.setScalarState_two_order_read_lookup
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctx : Option Nat} {locals : SvState} {e : PExpr}
    {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hreadN : ∀ y ∈ E.readsV env elems ctx e, y ≠ n)
    (hreadM : ∀ y ∈ E.readsV env elems ctx e, y ≠ m) :
    ∀ y ∈ E.readsV env elems ctx e,
      SvState.lookup
          (locals ++ E.scalar.view (E.setScalarState (E.setScalarState st n vN) m vM).scalar) y =
        SvState.lookup
          (locals ++ E.scalar.view (E.setScalarState (E.setScalarState st m vM) n vN).scalar) y := by
  intro y hy
  have hleft := CoreMemDesign.setScalarState_view_lookup_two_of_ne
    (vN := vN) (vM := vM) hc hxN hxM
    (Ne.symm (hreadN y hy)) (Ne.symm (hreadM y hy))
  have hright := CoreMemDesign.setScalarState_view_lookup_two_of_ne
    (vN := vM) (vM := vN) hc hxM hxN
    (Ne.symm (hreadM y hy)) (Ne.symm (hreadN y hy))
  let lookupAppend : ∀ (a b : SvState) (q : String),
      SvState.lookup (a ++ b) q =
        (SvState.lookup a q).or (SvState.lookup b q) := by
    intro a
    induction a with
    | nil => intro b q; rfl
    | cons kv rest ih =>
        intro b q
        obtain ⟨k, w⟩ := kv
        simp only [List.cons_append, SvState.lookup]
        split
        · rfl
        · simp only [ih]
  rw [lookupAppend, lookupAppend, hleft, hright]

/-! Two distinct scalar writes commute once the cross-slot scalar values are
 explicitly equal.  This is the concrete cache-level frame used before any
 scheduler diamond is stated. -/
theorem CoreMemDesign.setScalarState_commute_of_cross_values
    {E : CoreMemDesign} {st : CoreMemState}
    {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hdecl : xN.decl ≠ xM.decl)
    (hvalM : (E.setScalarState st n vN).scalar xM = st.scalar xM)
    (hvalN : (E.setScalarState st m vM).scalar xN = st.scalar xN) :
    E.setScalarState (E.setScalarState st n vN) m vM =
      E.setScalarState (E.setScalarState st m vM) n vN := by
  have hvalM' := hvalM
  have hvalN' := hvalN
  simp only [CoreMemDesign.setScalarState, hxN] at hvalM'
  simp only [CoreMemDesign.setScalarState, hxM] at hvalN'
  simp only [Array.set!] at hvalM' hvalN'
  simp only [CoreMemDesign.setScalarState, hxN, hxM]
  simp only [Array.set!]
  rw [Array.setIfInBounds_comm _ _ hdecl]
  rw [hvalM', hvalN']

theorem CoreMemDesign.setScalarState_scalar_of_decl_ne
    {E : CoreMemDesign} {st : CoreMemState}
    {n m : String} {xN xM : VarId} {v : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hdecl : xN.decl ≠ xM.decl) :
    (E.setScalarState st n v).scalar xM = st.scalar xM := by
  obtain ⟨dcM, hdcM, -, -, -⟩ := Elab.resolve_some hxM
  obtain ⟨hpathM, -⟩ := Elab.declOf_some hdcM
  cases xM with
  | mk path decl =>
      have hpath0 : path = [] := by
        simpa using congrArg VarId.path hpathM
      subst path
      unfold CoreMemDesign.setScalarState
      rw [hxN, hc.store]
      simp [CoreMemDesign.scalarStore, hdecl]

/-! Coherence now discharges the cross-slot value conditions of the concrete
 write commutation theorem. -/
theorem CoreMemDesign.setScalarState_commute_of_coherent_decl_ne
    {E : CoreMemDesign} {st : CoreMemState}
    {n m : String} {xN xM : VarId} {vN vM : LVec}
    (hc : E.Coherent st)
    (hxN : E.scalar.resolve n = some xN)
    (hxM : E.scalar.resolve m = some xM)
    (hdecl : xN.decl ≠ xM.decl) :
    E.setScalarState (E.setScalarState st n vN) m vM =
      E.setScalarState (E.setScalarState st m vM) n vN := by
  apply CoreMemDesign.setScalarState_commute_of_cross_values hxN hxM hdecl
  · exact CoreMemDesign.setScalarState_scalar_of_decl_ne hc hxN hxM hdecl
  · exact CoreMemDesign.setScalarState_scalar_of_decl_ne hc hxM hxN (Ne.symm hdecl)

mutual

theorem CoreMemDesign.evalIdxV_congr {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {v v' : SvState} {mv : MemV} :
    ∀ (e : PExpr), (∀ x ∈ E.readsIdxV env elems e, SvState.lookup v x = SvState.lookup v' x) →
      E.evalIdxV env elems v mv e = E.evalIdxV env elems v' mv e
  | e, h => by
      unfold CoreMemDesign.readsIdxV at h
      unfold CoreMemDesign.evalIdxV
      cases he : evalInt env e with
      | ok i => rfl
      | error m =>
          rw [he] at h
          exact CoreMemDesign.evalV_congr none e h

theorem CoreMemDesign.evalIdxListV_congr {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {v v' : SvState} {mv : MemV} :
    ∀ (es : List PExpr),
      (∀ x ∈ E.readsIdxListV env elems es, SvState.lookup v x = SvState.lookup v' x) →
      E.evalIdxListV env elems v mv es = E.evalIdxListV env elems v' mv es
  | [], _ => by simp [CoreMemDesign.evalIdxListV]
  | e :: es, h => by
      simp only [CoreMemDesign.readsIdxListV, List.mem_append] at h
      simp only [CoreMemDesign.evalIdxListV]
      rw [CoreMemDesign.evalIdxV_congr e (fun x hx => h x (Or.inl hx)),
        CoreMemDesign.evalIdxListV_congr es (fun x hx => h x (Or.inr hx))]

/-- **`evalV` reads the view only at `readsV`**: two views that agree there give the same value. -/
theorem CoreMemDesign.evalV_congr {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {v v' : SvState} {mv : MemV} :
    ∀ (ctx : Option Nat) (e : PExpr), (∀ x ∈ E.readsV env elems ctx e, SvState.lookup v x = SvState.lookup v' x) →
      E.evalV env elems v mv ctx e = E.evalV env elems v' mv ctx e
  | ctx, .lit _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .ident _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .paramRef _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .genvarRef _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .enumRef _ _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .int _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .fill _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .typeBits _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .unsupported _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .sysCall _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .partSel _ _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .repl _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .reduce _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .cast _ _, h => by
      simp only [CoreMemDesign.readsV] at h; simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .functionCall name args, h => by
      cases args with
      | nil => simp [CoreMemDesign.evalV]
      | cons width rest =>
          cases rest with
          | nil => simp [CoreMemDesign.evalV]
          | cons operand rest =>
              cases rest with
              | nil =>
                  by_cases hn : name = sizeCastName
                  · subst name
                    cases width with
                    | int width =>
                        unfold CoreMemDesign.evalV
                        simp only [beq_self_eq_true, ↓reduceIte]
                        split
                        · rename_i declType operandWidth signed heq
                          have hty : E.sizeCastOperandType? env elems operand =
                              some (operandWidth, signed) := by
                            exact heq
                          have hoperand : ∀ x ∈ E.readsV env elems (some operandWidth) operand,
                              SvState.lookup v x = SvState.lookup v' x := by
                            intro x hx
                            apply h x
                            simp only [CoreMemDesign.readsV]
                            simp [hty]
                            exact Or.inr hx
                          rw [CoreMemDesign.evalV_congr (some operandWidth) operand hoperand]
                        · rfl
                    | _ => simp [CoreMemDesign.evalV]
                  · have hbeq : (name == sizeCastName) = false := beq_eq_false_iff_ne.mpr hn
                    unfold CoreMemDesign.evalV
                    simp [hbeq]
              | cons x xs => simp [CoreMemDesign.evalV]
  | ctx, .aggregateMember base path, h => by
      unfold CoreMemDesign.evalV CoreMemDesign.evalScalarV
      cases hpa : packageAggValueAt env base path with
      | ok a =>
        simp only [instExpr2, hpa]
        apply evalPure2_congr
        intro x hx
        rw [valLit2_idents] at hx
        simp at hx
      | error message =>
        simp [instExpr2, hpa, Expr2.idents]
  | ctx, .packageAggElem _ _ _, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      exact CoreMemDesign.evalScalarV_congr h
  | ctx, .arrayElem name indices, h => by
      cases indices with
      | nil =>
          simp only [CoreMemDesign.readsV] at h
          cases hmd : E.memDecl? name with
          | none =>
              simp only [CoreMemDesign.readsV, hmd] at h
              simp only [CoreMemDesign.evalV, hmd]
              exact CoreMemDesign.evalScalarV_congr h
          | some md =>
              simp [CoreMemDesign.evalV, hmd, CoreMemDesign.evalIdxListV,
                CoreMemDecl.readPathV]
      | cons i is =>
          cases is with
          | nil =>
              simp only [CoreMemDesign.readsV] at h
              simp only [CoreMemDesign.evalV]
              cases hmd : E.memDecl? name with
              | none =>
                  simp only [hmd] at h
                  cases hwidth : E.netArrayElemWidth? name with
                  | none =>
                      simp only [CoreMemDesign.evalV, hmd, hwidth, ↓reduceIte]
                      simp only [CoreMemDesign.readsV, hmd, hwidth] at h
                      exact CoreMemDesign.evalScalarV_congr h
                  | some width =>
                      simp only [CoreMemDesign.readsV, hmd, hwidth] at h
                      have hidx : E.evalIdxV env elems v mv i =
                          E.evalIdxV env elems v' mv i :=
                        CoreMemDesign.evalIdxV_congr i
                          (fun x hx => h x (List.mem_append_left _ hx))
                      rw [hidx]
                      cases hr : E.evalIdxV env elems v' mv i with
                      | timeout => rfl
                      | unsupported msg => rfl
                      | ok iv =>
                          simp only [hr]
                          apply CoreMemDesign.evalNetArrayElemV_congr
                          intro x hx
                          exact h x (List.mem_append_right _ hx)
              | some md =>
                  simp only [hmd] at h
                  rw [CoreMemDesign.evalIdxV_congr i h]
          | cons j js =>
              simp only [CoreMemDesign.readsV] at h
              cases hmd : E.memDecl? name with
              | none =>
                  simp only [CoreMemDesign.readsV, hmd] at h
                  simp only [CoreMemDesign.evalV, hmd]
                  exact CoreMemDesign.evalScalarV_congr h
              | some md =>
                  simp only [CoreMemDesign.readsV, hmd] at h
                  simp only [CoreMemDesign.evalV, hmd]
                  rw [CoreMemDesign.evalIdxListV_congr (i :: j :: js) h]
  | ctx, .arrayPart name indices mode a b, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      cases E.memDecl? name with
      | some _ => rfl
      | none => exact CoreMemDesign.evalScalarV_congr h
  | ctx, .bitSel base index, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr none base (fun x hx => h x (List.mem_append_left _ hx)),
          CoreMemDesign.evalIdxV_congr index (fun x hx => h x (List.mem_append_right _ hx))]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .unary op a, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr ctx a h]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .binary op a b, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr ctx a (fun x hx => h x (List.mem_append_left _ hx)),
          CoreMemDesign.evalV_congr ctx b (fun x hx => h x (List.mem_append_right _ hx))]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .ternary c a b, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr none c (fun x hx => h x (by simp [hx])),
          CoreMemDesign.evalV_congr ctx a (fun x hx => h x (by simp [hx])),
          CoreMemDesign.evalV_congr ctx b (fun x hx => h x (by simp [hx]))]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .concat xs, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalListV_congr xs h]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .resize w a, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr ctx a h]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .signedResize w a, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr ctx a h]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h
  | ctx, .squash2 w a, h => by
      simp only [CoreMemDesign.readsV] at h
      simp only [CoreMemDesign.evalV]
      split
      · rename_i hm
        simp only [hm, ↓reduceIte] at h
        rw [CoreMemDesign.evalV_congr ctx a h]
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        exact CoreMemDesign.evalScalarV_congr h

theorem CoreMemDesign.evalListV_congr {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {v v' : SvState} {mv : MemV} :
    ∀ (xs : List PExpr), (∀ x ∈ E.readsListV env elems xs, SvState.lookup v x = SvState.lookup v' x) →
      E.evalListV env elems v mv xs = E.evalListV env elems v' mv xs
  | [], _ => by simp [CoreMemDesign.evalListV]
  | e :: es, h => by
      simp only [CoreMemDesign.readsListV] at h
      simp only [CoreMemDesign.evalListV]
      rw [CoreMemDesign.evalV_congr none e (fun x hx => h x (List.mem_append_left _ hx)),
        CoreMemDesign.evalListV_congr es (fun x hx => h x (List.mem_append_right _ hx))]

end

#print axioms CoreMemDesign.evalV_congr

/-! A pure expression does not depend on the memory view.  This is the
frame fact used when a source-shaped `always_comb` body is replayed on the
state reconstructed from a scalar view. -/

mutual

theorem CoreMemDesign.evalV_mem_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {elems : List (String × Nat)} {v : SvState} {mv mw : MemV} :
    ∀ (ctx : Option Nat) (e : PExpr), PExpr.hasMemoryRead e = false →
      E.evalV env elems v mv ctx e = E.evalV env elems v mw ctx e
  | ctx, .lit _, h | ctx, .ident _, h | ctx, .paramRef _ _, h
  | ctx, .genvarRef _, h | ctx, .enumRef _ _ _, h | ctx, .int _, h
  | ctx, .fill _, h | ctx, .typeBits _ _, h | ctx, .unsupported _ _, h
  | ctx, .partSel _ _ _, h | ctx, .repl _ _, h | ctx, .reduce _ _, h
  | ctx, .cast _ _, h => by
      simp [CoreMemDesign.evalV, CoreMemDesign.evalScalarV]
  | ctx, .functionCall name args, h => by
      cases args with
      | nil => simp [CoreMemDesign.evalV]
      | cons width rest =>
          cases rest with
          | nil => simp [CoreMemDesign.evalV]
          | cons operand rest =>
              cases rest with
              | nil =>
                  by_cases hn : name = sizeCastName
                  · subst name
                    cases width with
                    | int width =>
                        unfold CoreMemDesign.evalV
                        simp only [beq_self_eq_true, ↓reduceIte]
                        split
                        · rename_i declType operandWidth signed heq
                          have ho : PExpr.hasMemoryRead operand = false := by
                            simpa [PExpr.hasMemoryRead, PExpr.hasMemoryReadList] using h
                          rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw)
                            (ctx := some operandWidth) operand ho]
                        · rfl
                    | _ => simp [CoreMemDesign.evalV]
                  · have hbeq : (name == sizeCastName) = false := beq_eq_false_iff_ne.mpr hn
                    unfold CoreMemDesign.evalV
                    simp [hbeq]
              | cons x xs => simp [CoreMemDesign.evalV]
  | ctx, .bitSel base index, h => by
      have hh := h
      simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hh
      have hb : PExpr.hasMemoryRead base = false := hh.1
      have hi : PExpr.hasMemoryRead index = false := hh.2
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        cases he : evalInt env index with
        | ok i =>
            simp only [CoreMemDesign.evalIdxV, he]
            rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) none base hb]
        | error msg =>
            simp only [he, CoreMemDesign.evalIdxV]
            rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) none base hb,
              CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) none index hi]
      · rfl
  | ctx, .unary op a, h => by
      have ha : PExpr.hasMemoryRead a = false := by simpa [PExpr.hasMemoryRead] using h
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx a ha]
      · rfl
  | ctx, .binary op a b, h => by
      have hh := h
      simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hh
      have ha := hh.1
      have hb := hh.2
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx a ha,
          CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx b hb]
      · rfl
  | ctx, .ternary c a b, h => by
      have hh := h
      simp only [PExpr.hasMemoryRead, Bool.or_eq_false_iff] at hh
      have hc := hh.1.1
      have ha := hh.1.2
      have hb := hh.2
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) none c hc,
          CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx a ha,
          CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx b hb]
      · rfl
  | ctx, .concat xs, h => by
      have hs : PExpr.hasMemoryReadList xs = false := by simpa [PExpr.hasMemoryRead] using h
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        have hall : ∀ e ∈ xs, PExpr.hasMemoryRead e = false := by
          intro e he
          have hallRec : ∀ ys : List PExpr, PExpr.hasMemoryReadList ys = false →
              ∀ z ∈ ys, PExpr.hasMemoryRead z = false := by
            intro ys; induction ys with
            | nil => intro _ z hz; simp at hz
            | cons y ys ih =>
                intro hh z hz
                simp only [PExpr.hasMemoryReadList, Bool.or_eq_false_iff] at hh
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact hh.1
                · exact ih hh.2 z hz
          exact hallRec xs hs e he
        rw [CoreMemDesign.evalListV_mem_congr_of_pure xs hall]
      · rfl
  | ctx, .resize w a, h | ctx, .signedResize w a, h
  | ctx, .squash2 w a, h => by
      have ha : PExpr.hasMemoryRead a = false := by simpa [PExpr.hasMemoryRead] using h
      unfold CoreMemDesign.evalV
      split
      · rename_i hm
        rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) ctx a ha]
      · rfl
  | ctx, .sysCall _ _, h | ctx, .aggregateMember _ _, h
  | ctx, .packageAggElem _ _ _, h => by
      simp [CoreMemDesign.evalV, CoreMemDesign.evalScalarV, CoreMemDesign.widthsOf, instExpr2]
  | ctx, .arrayElem _ _, h | ctx, .arrayPart _ _ _ _ _, h => by
      simp [PExpr.hasMemoryRead] at h

theorem CoreMemDesign.evalListV_mem_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {elems : List (String × Nat)} {v : SvState} {mv mw : MemV} :
    ∀ (xs : List PExpr), (∀ e ∈ xs, PExpr.hasMemoryRead e = false) →
      E.evalListV env elems v mv xs = E.evalListV env elems v mw xs
  | [], _ => by simp [CoreMemDesign.evalListV]
  | e :: xs, h => by
      simp only [CoreMemDesign.evalListV]
      rw [CoreMemDesign.evalV_mem_congr_of_pure (mv := mv) (mw := mw) none e (h e (by simp)),
        CoreMemDesign.evalListV_mem_congr_of_pure xs (fun x hx => h x (by simp [hx]))]

end

theorem CoreMemDesign.evalExprLocals_mem_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {ctx : Option Nat} {e : PExpr}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hmem : PExpr.hasMemoryRead e = false)
    (hcall : PExpr.hasFunctionCall e = false) :
    E.evalExprLocals env E.elems st₁ ctx [] e = E.evalExprLocals env E.elems st₂ ctx [] e := by
  have heq₁ := CoreMemDesign.evalExprLocals_eq_evalV hm₁ env E.elems ctx e hcall
  have heq₂ := CoreMemDesign.evalExprLocals_eq_evalV hm₂ env E.elems ctx e hcall
  have hmemv := CoreMemDesign.evalV_mem_congr_of_pure (E := E) (env := env)
    (elems := E.elems) (v := E.scalar.view st₂.scalar)
    (mv := E.memOf st₁.memory) (mw := E.memOf st₂.memory) ctx e hmem
  rw [heq₁, heq₂, hview, hmemv]

theorem CoreMemDesign.evalMemExprListLocals_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {exprs : List PExpr}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hpure : ∀ expr ∈ exprs,
      PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    E.evalMemExprListLocals env E.elems st₁ [] exprs =
      E.evalMemExprListLocals env E.elems st₂ [] exprs := by
  induction exprs with
  | nil => simp [CoreMemDesign.evalMemExprListLocals]
  | cons expr rest ih =>
      have hexpr := hpure expr (by simp)
      have hrest : ∀ e ∈ rest,
          PExpr.hasMemoryRead e = false ∧ PExpr.hasFunctionCall e = false := by
        intro e he
        exact hpure e (by simp [he])
      simp only [CoreMemDesign.evalMemExprListLocals, Res.bind_eq_ok]
      rw [CoreMemDesign.evalExprLocals_mem_congr_of_pure hm₁ hm₂ hview
        hexpr.1 hexpr.2, ih hrest]

theorem CoreMemDesign.evalMemExprList_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {exprs : List PExpr}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hpure : ∀ expr ∈ exprs,
      PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    evalMemExprList E env E.elems st₁ exprs =
      evalMemExprList E env E.elems st₂ exprs := by
  induction exprs with
  | nil => simp [evalMemExprList]
  | cons expr rest ih =>
      have hexpr := hpure expr (by simp)
      have hrest : ∀ e ∈ rest,
          PExpr.hasMemoryRead e = false ∧ PExpr.hasFunctionCall e = false := by
        intro e he
        exact hpure e (by simp [he])
      have heq := CoreMemDesign.evalExprLocals_mem_congr_of_pure
        (env := env) (ctx := none) hm₁ hm₂ hview hexpr.1 hexpr.2
      simp only [evalMemExprList, Res.bind_eq_ok]
      have heq' : evalExpr E env E.elems st₁ none expr =
          evalExpr E env E.elems st₂ none expr := by
        simpa [CoreMemDesign.evalExpr] using heq
      rw [heq', ih hrest]

theorem CoreMemDesign.coreMemCaseHits_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {subject : LVec} {mode : CaseMode}
    {items : List (List PExpr × PStmt)}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hitems : ∀ patterns body, (patterns, body) ∈ items →
      ∀ expr ∈ patterns,
        PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    coreMemCaseHits E env E.elems st₁ subject mode items =
      coreMemCaseHits E env E.elems st₂ subject mode items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨patterns, body⟩ := item
      have hpatterns := hitems patterns body (by simp)
      have hrest : ∀ ps b, (ps, b) ∈ rest → ∀ expr ∈ ps,
          PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false := by
        intro ps b hmem
        exact hitems ps b (by simp [hmem])
      have hlist := CoreMemDesign.evalMemExprList_congr_of_pure
        (E := E) (env := env) hm₁ hm₂ hview (fun expr he => hpatterns expr he)
      simp only [coreMemCaseHits, hlist]
      rw [ih hrest]

theorem CoreMemDesign.coreMemSelectCase_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {subject : LVec} {mode : CaseMode}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hitems : ∀ patterns body, (patterns, body) ∈ items →
      ∀ expr ∈ patterns,
        PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    coreMemSelectCase E env E.elems st₁ subject mode items default? =
      coreMemSelectCase E env E.elems st₂ subject mode items default? := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨patterns, body⟩ := item
      have hpatterns := hitems patterns body (by simp)
      have hrest : ∀ ps b, (ps, b) ∈ rest → ∀ expr ∈ ps,
          PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false := by
        intro ps b hmem
        exact hitems ps b (by simp [hmem])
      have hlist := CoreMemDesign.evalMemExprList_congr_of_pure
        (E := E) (env := env) hm₁ hm₂ hview (fun expr he => hpatterns expr he)
      cases hv₁ : evalMemExprList E env E.elems st₁ patterns with
      | timeout =>
          have hv₂ : evalMemExprList E env E.elems st₂ patterns = .timeout := by
            rw [← hlist, hv₁]
          simp [coreMemSelectCase, hv₁, hv₂]
      | unsupported msg =>
          have hv₂ : evalMemExprList E env E.elems st₂ patterns = .unsupported msg := by
            rw [← hlist, hv₁]
          simp [coreMemSelectCase, hv₁, hv₂]
      | ok values =>
          have hv₂ : evalMemExprList E env E.elems st₂ patterns = .ok values := by
            rw [← hlist, hv₁]
          simp [coreMemSelectCase, hv₁, hv₂]
          split
          · rfl
          · exact ih hrest

theorem CoreMemDesign.combCaseBranch_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hsubject : PExpr.hasMemoryRead subject = false ∧
      PExpr.hasFunctionCall subject = false)
    (hitems : ∀ patterns body, (patterns, body) ∈ items →
      ∀ expr ∈ patterns,
        PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    E.combCaseBranch env E.elems st₁ [] subject items default? mode check =
      E.combCaseBranch env E.elems st₂ [] subject items default? mode check := by
  have hsubject' := CoreMemDesign.evalExprLocals_mem_congr_of_pure
    (env := env) (ctx := none) hm₁ hm₂ hview hsubject.1 hsubject.2
  unfold CoreMemDesign.combCaseBranch
  cases hs : E.evalExprLocals env E.elems st₂ none [] subject with
  | timeout =>
      have hs₁ : E.evalExprLocals env E.elems st₁ none [] subject = .timeout := by
        rw [hsubject']
        exact hs
      simp [hs, hs₁]
  | unsupported msg =>
      have hs₁ : E.evalExprLocals env E.elems st₁ none [] subject = .unsupported msg := by
        rw [hsubject']
        exact hs
      simp [hs, hs₁]
  | ok sv =>
      have hs₁ : E.evalExprLocals env E.elems st₁ none [] subject = .ok sv := by
        rw [hsubject']
        exact hs
      by_cases hcheck : check != .none
      · simp [hs, hs₁, hcheck]
        rw [CoreMemDesign.coreMemCaseHits_congr_of_pure hm₁ hm₂ hview hitems]
        simp [CoreMemDesign.coreMemSelectCase_congr_of_pure hm₁ hm₂ hview hitems]
      · simp [hs, hs₁, hcheck,
          CoreMemDesign.coreMemSelectCase_congr_of_pure hm₁ hm₂ hview hitems]

theorem CoreMemDesign.evalExpr_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {e : PExpr}
    (hm₁ : E.MemCoherent st₁.memory) (hm₂ : E.MemCoherent st₂.memory)
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hmem : PExpr.hasMemoryRead e = false)
    (hcall : PExpr.hasFunctionCall e = false) :
    E.evalExpr env E.elems st₁ none e = E.evalExpr env E.elems st₂ none e := by
  exact CoreMemDesign.evalExprLocals_mem_congr_of_pure hm₁ hm₂ hview hmem hcall

theorem CoreMemDesign.readChangedExpr_congr_of_pure {E : CoreMemDesign}
    {before₁ before₂ after₁ after₂ : CoreMemState} {expr : PExpr}
    (hm₁ : E.MemCoherent before₁.memory) (hm₂ : E.MemCoherent before₂.memory)
    (hm₃ : E.MemCoherent after₁.memory) (hm₄ : E.MemCoherent after₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hafter : E.scalar.view after₁.scalar = E.scalar.view after₂.scalar)
    (hmem : PExpr.hasMemoryRead expr = false)
    (hcall : PExpr.hasFunctionCall expr = false) :
    E.readChangedExpr before₁ after₁ expr = E.readChangedExpr before₂ after₂ expr := by
  simp only [CoreMemDesign.readChangedExpr, hmem, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [CoreMemDesign.evalExpr_congr_of_pure hm₁ hm₂ hbefore hmem hcall,
    CoreMemDesign.evalExpr_congr_of_pure hm₃ hm₄ hafter hmem hcall]

theorem CoreMemDesign.readChanged_congr_of_pure {E : CoreMemDesign}
    {before₁ before₂ after₁ after₂ : CoreMemState} {reads : List PExpr}
    (hm₁ : E.MemCoherent before₁.memory) (hm₂ : E.MemCoherent before₂.memory)
    (hm₃ : E.MemCoherent after₁.memory) (hm₄ : E.MemCoherent after₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hafter : E.scalar.view after₁.scalar = E.scalar.view after₂.scalar)
    (hpure : ∀ expr ∈ reads, PExpr.hasMemoryRead expr = false ∧
      PExpr.hasFunctionCall expr = false) :
    E.readChanged before₁ after₁ reads = E.readChanged before₂ after₂ reads := by
  induction reads with
  | nil => rfl
  | cons expr rest ih =>
      have hrest : ∀ e ∈ rest, PExpr.hasMemoryRead e = false ∧
          PExpr.hasFunctionCall e = false := by
        intro e he
        exact hpure e (by simp [he])
      simp only [CoreMemDesign.readChanged]
      rw [CoreMemDesign.readChangedExpr_congr_of_pure hm₁ hm₂ hm₃ hm₄ hbefore hafter
        (hpure expr (by simp)).1 (hpure expr (by simp)).2]
      cases hread : E.readChangedExpr before₂ after₂ expr with
      | timeout => simp [hread]
      | unsupported msg => simp [hread]
      | ok changed =>
          simp only [hread, Res.ok_bind]
          by_cases hchanged : changed = true
          · simp [hchanged]
          · simp only [hchanged, Bool.false_eq_true, ↓reduceIte]
            exact ih hrest

theorem CoreMemDesign.readChangedAt_congr_of_pure {E : CoreMemDesign}
    {before₁ before₂ after₁ after₂ : CoreMemState}
    {beforeView₁ beforeView₂ afterView₁ afterView₂ : SvState}
    {index : Nat} {reads : List PExpr}
    (hm₁ : E.MemCoherent before₁.memory) (hm₂ : E.MemCoherent before₂.memory)
    (hm₃ : E.MemCoherent after₁.memory) (hm₄ : E.MemCoherent after₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hafter : E.scalar.view after₁.scalar = E.scalar.view after₂.scalar)
    (hbeforeView : beforeView₁ = beforeView₂) (hafterView : afterView₁ = afterView₂)
    (hpure : ∀ expr ∈ reads, PExpr.hasMemoryRead expr = false ∧
      PExpr.hasFunctionCall expr = false) :
    E.readChangedAt before₁ after₁ beforeView₁ afterView₁ index reads =
      E.readChangedAt before₂ after₂ beforeView₂ afterView₂ index reads := by
  have hreads := CoreMemDesign.readChanged_congr_of_pure hm₁ hm₂ hm₃ hm₄ hbefore hafter hpure
  have hfiltered : E.readChanged before₁ after₁ (reads.filter (fun e => !coreMemScalarRead e)) =
      E.readChanged before₂ after₂ (reads.filter (fun e => !coreMemScalarRead e)) :=
    CoreMemDesign.readChanged_congr_of_pure hm₁ hm₂ hm₃ hm₄ hbefore hafter
      (fun e he => hpure e (List.mem_filter.mp he).1)
  cases hc : E.compiledCombReads[index]? with
  | none => simp only [CoreMemDesign.readChangedAt, hc, hbeforeView, hafterView, hreads, hfiltered]
  | some compiled =>
      cases compiled <;>
        simp only [CoreMemDesign.readChangedAt, hc, hbeforeView, hafterView, hreads, hfiltered]

theorem CoreMemDesign.readChangedAt_comb_congr_of_pure {E : CoreMemDesign}
    {before₁ before₂ after₁ after₂ : CoreMemState}
    {beforeView₁ beforeView₂ afterView₁ afterView₂ : SvState}
    {index : Nat} {body : PStmt}
    (hm₁ : E.MemCoherent before₁.memory) (hm₂ : E.MemCoherent before₂.memory)
    (hm₃ : E.MemCoherent after₁.memory) (hm₄ : E.MemCoherent after₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hafter : E.scalar.view after₁.scalar = E.scalar.view after₂.scalar)
    (hbeforeView : beforeView₁ = beforeView₂) (hafterView : afterView₁ = afterView₂)
    (hpure : ∀ expr ∈ coreMemCombExternalReadExprs body,
      PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false) :
    E.readChangedAt before₁ after₁ beforeView₁ afterView₁ index
        (coreMemCombExternalReadExprs body) =
      E.readChangedAt before₂ after₂ beforeView₂ afterView₂ index
        (coreMemCombExternalReadExprs body) := by
  exact E.readChangedAt_congr_of_pure hm₁ hm₂ hm₃ hm₄ hbefore hafter hbeforeView hafterView hpure

/-! Branch congruence uses the parser-native read set, including flat-cell reads. -/
theorem CoreMemDesign.combIfBranch_congr_of_pure {E : CoreMemDesign} {env : IEnv}
    {st₁ st₂ : CoreMemState} {locals : SvState} {cond : PExpr}
    {yes : PStmt} {no : Option PStmt}
    (hview : E.scalar.view st₁.scalar = E.scalar.view st₂.scalar)
    (hne : E.elems ≠ []) (hcond : CoreMemDesign.combExprB cond = true) :
    E.combIfBranch env E.elems st₁ locals cond yes no =
      E.combIfBranch env E.elems st₂ locals cond yes no := by
  simp only [CoreMemDesign.combExprB, Bool.and_eq_true] at hcond
  obtain ⟨⟨hcall, hmem⟩, htest⟩ := hcond
  have htest' : PExpr.hasTestPlusargs cond = false := by simpa using htest
  have heq := CoreMemDesign.evalExprLocals_congr_readsV_of_pure
    (E := E) (env := env) (elems := E.elems) (st := st₁) (st' := st₂)
    (ctx := some 1) (locals := locals) (e := cond)
    (by simpa using hmem) (by simpa using hcall) hne (by
      intro x hx
      simp [hview])
  simp [CoreMemDesign.combIfBranch, htest', heq]

/-! A scalar blocking leaf preserves both coherence judgments.  This is the
state-side companion to `execCombStmtAtView_blocking_frame`; composition rules
can use it without opening the evaluator again. -/
theorem CoreMemDesign.execCombStmtAtView_blocking_coherent
    {E : CoreMemDesign} {env : IEnv} {st : CoreMemState} {view : SvState}
    {st' : CoreMemState} {view' : SvState} {n : String} {value : PExpr}
    (hc : E.Coherent st) (hm : E.MemCoherent st.memory)
    (hbody : E.combBodyB (.blockingAssign n value) = true)
    (h : E.execCombStmtAtView env E.elems st view (.blockingAssign n value) = .ok (st', view')) :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  simp only [CoreMemDesign.combBodyB, Bool.and_eq_true] at hbody
  obtain ⟨htarget, hexpr⟩ := hbody
  simp only [CoreMemDesign.combExprBE, CoreMemDesign.combExprB, Bool.and_eq_true] at hexpr
  obtain ⟨⟨⟨hfc, hmem⟩, htest⟩, hflat⟩ := hexpr
  have hwidth : (E.scalarWidth? n).isSome = true := htarget
  cases hw : E.scalarTarget n with
  | none => simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel, hw] at h
  | some width =>
    have hw' : E.scalarWidth? n = some width := hw
    simp only [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel, hw,
      htest, Bool.false_eq_true, ↓reduceIte, Res.bind_eq_ok] at h
    obtain ⟨a, ha, hpair⟩ := h
    simp only [Res.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have htest' : PExpr.hasTestPlusargs value = false := by simpa using htest
    simp [hw, htest'] at ha
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := ha
    obtain ⟨xid, hxid⟩ := CoreMemDesign.scalarWidth?_some (E := E) (n := n) (by
      simpa [hw'] using hwidth)
    refine ⟨(CoreMemDesign.setV_spec hc hxid x).2, ?_⟩
    rw [E.setScalarState_memory]
    exact hm

/-- A scalar blocking leaf exposes its raw retained-view update and preserves
the state and memory coherence judgments needed by composition. -/
theorem CoreMemDesign.execCombStmtAtView_blocking_view
    {E : CoreMemDesign} {env : IEnv} {st : CoreMemState} {view : SvState}
    {st' : CoreMemState} {view' : SvState} {n : String} {value : PExpr}
    (hc : E.Coherent st) (hm : E.MemCoherent st.memory)
    (hbody : E.combBodyB (.blockingAssign n value) = true)
    (h : E.execCombStmtAtView env E.elems st view (.blockingAssign n value) = .ok (st', view')) :
    (∃ x, view' = SvState.set view n x) ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  simp only [CoreMemDesign.combBodyB, Bool.and_eq_true] at hbody
  obtain ⟨htarget, hexpr⟩ := hbody
  simp only [CoreMemDesign.combExprBE, CoreMemDesign.combExprB, Bool.and_eq_true] at hexpr
  obtain ⟨⟨⟨hfc, hmem⟩, htest⟩, hflat⟩ := hexpr
  have hwidth : (E.scalarWidth? n).isSome = true := htarget
  cases hw : E.scalarTarget n with
  | none => simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel, hw] at h
  | some width =>
    have hw' : E.scalarWidth? n = some width := hw
    simp only [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel, hw,
      htest, Bool.false_eq_true, ↓reduceIte, Res.bind_eq_ok] at h
    obtain ⟨a, ha, hpair⟩ := h
    simp only [Res.ok.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have htest' : PExpr.hasTestPlusargs value = false := by simpa using htest
    simp [hw, htest'] at ha
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := ha
    obtain ⟨xid, hxid⟩ := CoreMemDesign.scalarWidth?_some (E := E) (n := n) (by
      simpa [hw'] using hwidth)
    have hset := CoreMemDesign.setV_spec hc hxid x
    refine ⟨⟨x, rfl⟩, hset.2, ?_⟩
    · rw [E.setScalarState_memory]
      exact hm

/-! Statement-list composition is independent of the particular comb
statement rule.  Once each admitted leaf/branch rule supplies this small
coherence receipt, a block needs no second semantic interpreter. -/
def CoreMemDesign.CombStmtCoherent (E : CoreMemDesign) (env : IEnv) (stmt : PStmt) : Prop :=
  ∀ (fuel : Nat) (st : CoreMemState) (view locals : SvState)
    (st' : CoreMemState) (view' locals' : SvState),
    E.Coherent st → E.MemCoherent st.memory →
    E.execCombStmtFuel env E.elems st view locals fuel stmt = .ok (st', view', locals') →
    E.Coherent st' ∧ E.MemCoherent st'.memory

def CoreMemDesign.CombStmtViewAligned (E : CoreMemDesign) (env : IEnv) (stmt : PStmt) : Prop :=
  ∀ (fuel : Nat) (st : CoreMemState) (view locals : SvState)
    (st' : CoreMemState) (view' locals' : SvState),
    E.Coherent st → E.MemCoherent st.memory → view = E.scalar.view st.scalar →
    E.execCombStmtFuel env E.elems st view locals fuel stmt = .ok (st', view', locals') →
    view' = E.scalar.view st'.scalar

def CoreMemDesign.CombStmtAtViewStable (E : CoreMemDesign) (env : IEnv) (stmt : PStmt) : Prop :=
  ∀ (st₁ st₂ : CoreMemState) (view₁ view₂ : SvState)
    (st₁' st₂' : CoreMemState) (view₁' view₂' : SvState),
    E.Coherent st₁ → E.Coherent st₂ → E.MemCoherent st₁.memory → E.MemCoherent st₂.memory →
    view₁ = E.scalar.view st₁.scalar → view₂ = E.scalar.view st₂.scalar →
    E.scalar.view st₁.scalar = E.scalar.view st₂.scalar →
    E.execCombStmtAtView env E.elems st₁ view₁ stmt = .ok (st₁', view₁') →
    E.execCombStmtAtView env E.elems st₂ view₂ stmt = .ok (st₂', view₂') →
    view₁' = view₂'

def CoreMemDesign.CombStmtViewCongr (E : CoreMemDesign) (env : IEnv) (stmt : PStmt) : Prop :=
  ∀ (st₁ st₂ : CoreMemState) (view₁ view₂ : SvState)
    (st₁' st₂' : CoreMemState) (view₁' view₂' : SvState),
    E.Coherent st₁ → E.Coherent st₂ → E.MemCoherent st₁.memory → E.MemCoherent st₂.memory →
    E.scalar.view st₁.scalar = E.scalar.view st₂.scalar → view₁ = view₂ →
    E.execCombStmtAtView env E.elems st₁ view₁ stmt = .ok (st₁', view₁') →
    E.execCombStmtAtView env E.elems st₂ view₂ stmt = .ok (st₂', view₂') →
    view₁' = view₂'

def CoreMemDesign.CombStmtViewRefines (E : CoreMemDesign) (env : IEnv) (stmt : PStmt) : Prop :=
  ∀ (st₁ st₂ : CoreMemState) (view₁ view₂ : SvState)
    (st₂' : CoreMemState) (view₂' : SvState),
    E.Coherent st₁ → E.Coherent st₂ → E.MemCoherent st₁.memory → E.MemCoherent st₂.memory →
    E.scalar.view st₁.scalar = E.scalar.view st₂.scalar → view₁ = view₂ →
    E.execCombStmtAtView env E.elems st₂ view₂ stmt = .ok (st₂', view₂') →
    ∃ st₁' view₁',
      E.execCombStmtAtView env E.elems st₁ view₁ stmt = .ok (st₁', view₁') ∧ view₁' = view₂'

mutual
 theorem CoreMemDesign.execCombStmtFuel_succ_of_ok
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {view locals : SvState} {fuel : Nat} {stmt : PStmt}
    {r : CoreMemState × SvState × SvState}
    (h : E.execCombStmtFuel env elems st view locals fuel stmt = .ok r) :
    E.execCombStmtFuel env elems st view locals (fuel + 1) stmt = .ok r := by
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      cases stmt with
      | localDecl name width init => simpa [CoreMemDesign.execCombStmtFuel] using h
      | automaticDecl name width init => simpa [CoreMemDesign.execCombStmtFuel] using h
      | blockingAssign name value => simpa [CoreMemDesign.execCombStmtFuel] using h
      | blockingAssignL target value =>
          cases target with
          | ident name =>
              simp only [CoreMemDesign.execCombStmtFuel] at h ⊢
              exact CoreMemDesign.execCombStmtFuel_succ_of_ok h
          | bitSel name index => simpa [CoreMemDesign.execCombStmtFuel] using h
          | partSel name msb lsb => simpa [CoreMemDesign.execCombStmtFuel] using h
          | concat parts => simpa [CoreMemDesign.execCombStmtFuel] using h
          | arrayElem name indices =>
              cases indices with
              | nil => simp only [CoreMemDesign.execCombStmtFuel] at h ⊢; exact h
              | cons head tail =>
                  cases tail <;> simp only [CoreMemDesign.execCombStmtFuel] at h ⊢ <;> exact h
          | arrayBitSel name indices bit =>
              cases indices <;> simp [CoreMemDesign.execCombStmtFuel] at h ⊢
          | arrayPart name indices mode a b =>
              cases indices <;> simp [CoreMemDesign.execCombStmtFuel] at h ⊢
          | aggregateMember base path => simpa [CoreMemDesign.execCombStmtFuel] using h
      | ifStmt cond yes no =>
          simp only [CoreMemDesign.execCombStmtFuel] at h ⊢
          cases hb : E.combIfBranch env elems st locals cond yes no with
          | timeout => simp [hb] at h
          | unsupported msg => simp [hb] at h
          | ok branch =>
              simp only [hb, Res.ok_bind] at h ⊢
              cases branch with
              | none => simpa using h
              | some body => simpa using CoreMemDesign.execCombStmtFuel_succ_of_ok h
      | block body =>
          simp only [CoreMemDesign.execCombStmtFuel] at h ⊢
          exact CoreMemDesign.execCombStmtsFuel_succ_of_ok h
      | forLoop iterator init condition step body =>
          simp only [CoreMemDesign.execCombStmtFuel] at h ⊢
          cases hv : forValues2Route env iterator init condition step with
          | timeout => simp [hv] at h
          | unsupported msg => simp [hv] at h
          | ok values =>
              simp only [hv] at h ⊢
              simpa using CoreMemDesign.execCombLoopValuesFuel_succ_of_ok h
      | caseStmt subject items default mode check =>
          simp only [CoreMemDesign.execCombStmtFuel] at h ⊢
          cases hb : E.combCaseBranch env elems st locals subject items default mode check with
          | timeout => simp [hb] at h
          | unsupported msg => simp [hb] at h
          | ok branch =>
              simp only [hb, Res.ok_bind] at h ⊢
              cases branch with
              | none => simpa using h
              | some body => simpa using CoreMemDesign.execCombStmtFuel_succ_of_ok h
      | nbaAssign target value => simpa [CoreMemDesign.execCombStmtFuel] using h
      | nbaAssignL target value => simpa [CoreMemDesign.execCombStmtFuel] using h
      | unsupported kind text => simpa [CoreMemDesign.execCombStmtFuel] using h

 theorem CoreMemDesign.execCombStmtsFuel_succ_of_ok
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {view locals : SvState} {fuel : Nat} {body : List PStmt}
    {r : CoreMemState × SvState × SvState}
    (h : E.execCombStmtsFuel env elems st view locals fuel body = .ok r) :
    E.execCombStmtsFuel env elems st view locals (fuel + 1) body = .ok r := by
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtsFuel] at h
  | succ fuel =>
      cases body with
      | nil => simpa [CoreMemDesign.execCombStmtsFuel] using h
      | cons stmt rest =>
          simp only [CoreMemDesign.execCombStmtsFuel, Res.bind_eq_ok] at h ⊢
          obtain ⟨mid, hstmt, hrest⟩ := h
          have hstmt' := CoreMemDesign.execCombStmtFuel_succ_of_ok hstmt
          have hrest' := CoreMemDesign.execCombStmtsFuel_succ_of_ok hrest
          exact ⟨mid, hstmt', hrest'⟩

 theorem CoreMemDesign.execCombLoopValuesFuel_succ_of_ok
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {view locals : SvState} {fuel : Nat} {values : List Int}
    {body : PStmt} {iterator : String} {r : CoreMemState × SvState × SvState}
    (h : E.execCombLoopValuesFuel env elems st view locals fuel values body iterator = .ok r) :
    E.execCombLoopValuesFuel env elems st view locals (fuel + 1) values body iterator = .ok r := by
  cases fuel with
  | zero => simp [CoreMemDesign.execCombLoopValuesFuel] at h
  | succ fuel =>
      cases values with
      | nil => simpa [CoreMemDesign.execCombLoopValuesFuel] using h
      | cons i rest =>
          simp only [CoreMemDesign.execCombLoopValuesFuel, Res.bind_eq_ok] at h ⊢
          obtain ⟨mid, hstmt, hrest⟩ := h
          have hstmt' := CoreMemDesign.execCombStmtFuel_succ_of_ok hstmt
          have hrest' := CoreMemDesign.execCombLoopValuesFuel_succ_of_ok hrest
          exact ⟨mid, hstmt', hrest'⟩
end

/-! Fuel-indexed refinement keeps statement composition honest: a source block
consumes one fuel cell before its child, so a child receipt must be available at
the remaining fuel rather than silently reusing the public fixed-fuel wrapper. -/
def CoreMemDesign.CombStmtViewRefinesFuel (E : CoreMemDesign) (env : IEnv)
    (fuel : Nat) (stmt : PStmt) : Prop :=
  ∀ (st₁ st₂ : CoreMemState) (view₁ view₂ : SvState)
    (st₂' : CoreMemState) (view₂' locals₂' : SvState),
    E.Coherent st₁ → E.Coherent st₂ → E.MemCoherent st₁.memory → E.MemCoherent st₂.memory →
    E.scalar.view st₁.scalar = E.scalar.view st₂.scalar → view₁ = view₂ →
    E.execCombStmtFuel env E.elems st₂ view₂ [] fuel stmt = .ok (st₂', view₂', locals₂') →
    ∃ st₁' view₁' locals₁',
      E.execCombStmtFuel env E.elems st₁ view₁ [] fuel stmt = .ok (st₁', view₁', locals₁') ∧
        view₁' = view₂'

theorem CoreMemDesign.combStmtViewRefinesFuel_blocking
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssign n value) = true) :
    E.CombStmtViewRefinesFuel env (fuel + 1) (.blockingAssign n value) := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  simp only [CoreMemDesign.combBodyB, Bool.and_eq_true] at hbody
  obtain ⟨htarget, hexpr⟩ := hbody
  simp only [CoreMemDesign.combExprBE, CoreMemDesign.combExprB, Bool.and_eq_true] at hexpr
  obtain ⟨⟨⟨hcall, hmem⟩, htest⟩, hflat⟩ := hexpr
  have hcall' : PExpr.hasFunctionCall value = false := by simpa using hcall
  have hmem' : PExpr.hasMemoryRead value = false := by simpa using hmem
  have htest' : PExpr.hasTestPlusargs value = false := by simpa using htest
  cases hw : E.scalarTarget n with
  | none => simp [CoreMemDesign.execCombStmtFuel, hw] at h₂
  | some width =>
      have hvalueEq := CoreMemDesign.evalExprLocals_mem_congr_of_pure
        (E := E) (env := env) (st₁ := st₁) (st₂ := st₂) (ctx := some width)
        hm₁ hm₂ hview hmem' hcall'
      simp [CoreMemDesign.execCombStmtFuel, hw, htest'] at h₂
      obtain ⟨a, ha, hst₂, hview₂', hlocals₂'⟩ := h₂
      have hvalue₁ : E.evalExprLocals env E.elems st₁ (some width) [] value = .ok a := by
        rw [hvalueEq]
        exact ha
      have h₁ : E.execCombStmtFuel env E.elems st₁ view₁ [] (fuel + 1)
          (.blockingAssign n value) = .ok (E.setScalarState st₁ n a, SvState.set view₁ n a, []) := by
        simp [CoreMemDesign.execCombStmtFuel, hw, htest', hvalue₁]
      refine ⟨E.setScalarState st₁ n a, SvState.set view₁ n a, [], h₁, ?_⟩
      simpa [hviews] using hview₂'

theorem CoreMemDesign.combStmtViewRefinesFuel_blockingL_ident
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssignL (.ident n) value) = true) :
    E.CombStmtViewRefinesFuel env (fuel + 1) (.blockingAssignL (.ident n) value) := by
  have hblock : E.combBodyB (.blockingAssign n value) = true := by
    simpa [CoreMemDesign.combBodyB, CoreMemDesign.combTargetB] using hbody
  intro st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  cases fuel with
  | zero =>
      simp [CoreMemDesign.execCombStmtFuel] at h₂
  | succ fuel =>
      have h₂' : E.execCombStmtFuel env E.elems st₂ view₂ [] (fuel + 1)
          (.blockingAssign n value) = .ok (st₂', view₂', locals₂') := by
        simpa [CoreMemDesign.execCombStmtFuel] using h₂
      obtain ⟨st₁', view₁', locals₁', h₁', hview'⟩ :=
        CoreMemDesign.combStmtViewRefinesFuel_blocking hblock
          st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂'
      refine ⟨st₁', view₁', locals₁', ?_, hview'⟩
      simpa [CoreMemDesign.execCombStmtFuel] using h₁'

theorem CoreMemDesign.execCombStmtFuel_blockingL_ident_succ
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {view locals : SvState} {fuel : Nat}
    {n : String} {value : PExpr} :
    E.execCombStmtFuel env elems st view locals (fuel + 2)
        (.blockingAssignL (.ident n) value) =
      E.execCombStmtFuel env elems st view locals (fuel + 1)
        (.blockingAssign n value) := by
  simp [CoreMemDesign.execCombStmtFuel]

theorem CoreMemDesign.combStmtViewRefines_of_fuel
    {E : CoreMemDesign} {env : IEnv} {stmt : PStmt}
    (hstmt : E.CombStmtViewRefinesFuel env 4096 stmt) :
    E.CombStmtViewRefines env stmt := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  unfold CoreMemDesign.execCombStmtAtView at h₂ ⊢
  cases hrun₂ : E.execCombStmtFuel env E.elems st₂ view₂ [] 4096 stmt with
  | timeout => simp [hrun₂] at h₂
  | unsupported msg => simp [hrun₂] at h₂
  | ok result =>
      obtain ⟨midSt₂, midView₂, midLocals₂⟩ := result
      simp only [hrun₂, Res.ok_bind, Res.ok.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      obtain ⟨st₁', view₁', locals₁', h₁, hview'⟩ :=
        hstmt st₁ st₂ view₁ view₂ midSt₂ midView₂ midLocals₂
          hc₁ hc₂ hm₁ hm₂ hview hviews hrun₂
      refine ⟨st₁', view₁', ?_, hview'⟩
      simp [hrun₂, h₁]

theorem CoreMemDesign.combStmtViewRefinesFuel_block_single
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {stmt : PStmt}
    (hstmt : E.CombStmtViewRefinesFuel env fuel stmt) :
    E.CombStmtViewRefinesFuel env (fuel + 2) (.block [stmt]) := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  simp [CoreMemDesign.execCombStmtFuel, CoreMemDesign.execCombStmtsFuel] at h₂
  obtain ⟨midSt₂, midView₂, midLocals₂, hchild₂, hrest₂⟩ := h₂
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtsFuel] at hrest₂
  | succ fuel =>
      simp [CoreMemDesign.execCombStmtsFuel] at hrest₂
      obtain ⟨hstate₂, hview₂eq, hlocals₂⟩ := hrest₂
      subst st₂'
      subst view₂'
      subst locals₂'
      obtain ⟨st₁', view₁', locals₁', hchild₁, hviews'⟩ :=
        hstmt st₁ st₂ view₁ view₂ midSt₂ midView₂ midLocals₂
          hc₁ hc₂ hm₁ hm₂ hview hviews hchild₂
      refine ⟨st₁', view₁', locals₁', ?_, hviews'.trans rfl⟩
      simp only [CoreMemDesign.execCombStmtFuel, CoreMemDesign.execCombStmtsFuel,
        Res.bind_eq_ok]
      exact ⟨(st₁', view₁', locals₁'), hchild₁, rfl⟩

/-! Conditional refinement uses the parser-native read set, including flat-cell reads. -/
theorem CoreMemDesign.combStmtViewRefinesFuel_if
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {cond : PExpr}
    {yes : PStmt} {no : Option PStmt}
    (hne : E.elems ≠ []) (hcond : CoreMemDesign.combExprB cond = true)
    (hchild : ∀ (st : CoreMemState), E.Coherent st → E.MemCoherent st.memory →
      ∀ {body}, E.combIfBranch env E.elems st [] cond yes no = .ok (some body) →
        E.CombStmtViewRefinesFuel env fuel body) :
    E.CombStmtViewRefinesFuel env (fuel + 1) (.ifStmt cond yes no) := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  have hbranches := CoreMemDesign.combIfBranch_congr_of_pure
    (E := E) (env := env) (st₁ := st₁) (st₂ := st₂) (locals := [])
    (cond := cond) (yes := yes) (no := no) hview hne hcond
  cases hb₂ : E.combIfBranch env E.elems st₂ [] cond yes no with
  | timeout => simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
  | unsupported msg => simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
  | ok branch =>
      cases branch with
      | none =>
          have hb₁ : E.combIfBranch env E.elems st₁ [] cond yes no = .ok none := by
            rw [hbranches, hb₂]
          simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
          obtain ⟨rfl, rfl, rfl⟩ := h₂
          refine ⟨st₁, view₁, [], ?_, hviews⟩
          simp [CoreMemDesign.execCombStmtFuel, hb₁]
      | some body =>
          have hb₁ : E.combIfBranch env E.elems st₁ [] cond yes no = .ok (some body) := by
            rw [hbranches, hb₂]
          simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
          have hbody := hchild st₂ hc₂ hm₂ hb₂
          obtain ⟨st₁', view₁', locals₁', h₁, hview'⟩ :=
            hbody st₁ st₂ view₁ view₂ st₂' view₂' locals₂'
              hc₁ hc₂ hm₁ hm₂ hview hviews h₂
          refine ⟨st₁', view₁', locals₁', ?_, hview'⟩
          simp only [CoreMemDesign.execCombStmtFuel, hb₁, Res.ok_bind]
          exact h₁

theorem CoreMemDesign.combStmtViewRefinesFuel_case
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hbranchEq : ∀ (st₁ st₂ : CoreMemState),
      E.Coherent st₁ → E.Coherent st₂ → E.MemCoherent st₁.memory →
      E.MemCoherent st₂.memory → E.scalar.view st₁.scalar = E.scalar.view st₂.scalar →
      E.combCaseBranch env E.elems st₁ [] subject items default? mode check =
        E.combCaseBranch env E.elems st₂ [] subject items default? mode check)
    (hchild : ∀ (st : CoreMemState), E.Coherent st → E.MemCoherent st.memory →
      ∀ {body}, E.combCaseBranch env E.elems st [] subject items default? mode check =
        .ok (some body) → E.CombStmtViewRefinesFuel env fuel body) :
    E.CombStmtViewRefinesFuel env (fuel + 1)
      (.caseStmt subject items default? mode check) := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' locals₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  cases hb₂ : E.combCaseBranch env E.elems st₂ [] subject items default? mode check with
  | timeout => simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
  | unsupported msg => simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
  | ok branch =>
      have hb₁ := hbranchEq st₁ st₂ hc₁ hc₂ hm₁ hm₂ hview
      rw [hb₂] at hb₁
      cases branch with
      | none =>
          simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
          obtain ⟨rfl, rfl, rfl⟩ := h₂
          refine ⟨st₁, view₁, [], ?_, hviews⟩
          simp [CoreMemDesign.execCombStmtFuel, hb₁]
      | some body =>
          simp [CoreMemDesign.execCombStmtFuel, hb₂] at h₂
          have hbody := hchild st₂ hc₂ hm₂ hb₂
          obtain ⟨st₁', view₁', locals₁', h₁, hview'⟩ :=
            hbody st₁ st₂ view₁ view₂ st₂' view₂' locals₂'
              hc₁ hc₂ hm₁ hm₂ hview hviews h₂
          refine ⟨st₁', view₁', locals₁', ?_, hview'⟩
          simp only [CoreMemDesign.execCombStmtFuel, hb₁, Res.ok_bind]
          exact h₁

theorem CoreMemDesign.combStmtViewRefinesFuel_case_pure
    {E : CoreMemDesign} {env : IEnv} {fuel : Nat} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hsubject : PExpr.hasMemoryRead subject = false ∧
      PExpr.hasFunctionCall subject = false)
    (hitems : ∀ patterns body, (patterns, body) ∈ items →
      ∀ expr ∈ patterns,
        PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false)
    (hchild : ∀ (st : CoreMemState), E.Coherent st → E.MemCoherent st.memory →
      ∀ {body}, E.combCaseBranch env E.elems st [] subject items default? mode check =
        .ok (some body) → E.CombStmtViewRefinesFuel env fuel body) :
    E.CombStmtViewRefinesFuel env (fuel + 1)
      (.caseStmt subject items default? mode check) := by
  apply CoreMemDesign.combStmtViewRefinesFuel_case
  · intro st₁ st₂ hc₁ hc₂ hm₁ hm₂ hview
    exact CoreMemDesign.combCaseBranch_congr_of_pure hm₁ hm₂ hview hsubject hitems
  · exact hchild

theorem CoreMemDesign.combStmtViewRefines_block_single
    {E : CoreMemDesign} {env : IEnv} {stmt : PStmt}
    (hstmt : E.CombStmtViewRefinesFuel env 4094 stmt) :
    E.CombStmtViewRefines env (.block [stmt]) := by
  apply CoreMemDesign.combStmtViewRefines_of_fuel
  simpa using CoreMemDesign.combStmtViewRefinesFuel_block_single hstmt

/-! Limitation recorded for the flat-cell read-set repair: this wrapper carries
the same `combExprBE` restriction as `combStmtViewRefinesFuel_if`. -/
theorem CoreMemDesign.combStmtViewRefines_if_pure
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr}
    {yes : PStmt} {no : Option PStmt}
    (hne : E.elems ≠ []) (hcond : CoreMemDesign.combExprB cond = true)
    (hchild : ∀ (st : CoreMemState), E.Coherent st → E.MemCoherent st.memory →
      ∀ {body}, E.combIfBranch env E.elems st [] cond yes no = .ok (some body) →
        E.CombStmtViewRefinesFuel env 4095 body) :
    E.CombStmtViewRefines env (.ifStmt cond yes no) := by
  apply CoreMemDesign.combStmtViewRefines_of_fuel
  simpa using CoreMemDesign.combStmtViewRefinesFuel_if hne hcond hchild

theorem CoreMemDesign.combStmtViewRefines_case_pure
    {E : CoreMemDesign} {env : IEnv} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hsubject : PExpr.hasMemoryRead subject = false ∧
      PExpr.hasFunctionCall subject = false)
    (hitems : ∀ patterns body, (patterns, body) ∈ items →
      ∀ expr ∈ patterns,
        PExpr.hasMemoryRead expr = false ∧ PExpr.hasFunctionCall expr = false)
    (hchild : ∀ (st : CoreMemState), E.Coherent st → E.MemCoherent st.memory →
      ∀ {body}, E.combCaseBranch env E.elems st [] subject items default? mode check =
        .ok (some body) → E.CombStmtViewRefinesFuel env 4095 body) :
    E.CombStmtViewRefines env
      (.caseStmt subject items default? mode check) := by
  apply CoreMemDesign.combStmtViewRefines_of_fuel
  simpa using CoreMemDesign.combStmtViewRefinesFuel_case_pure hsubject hitems hchild

/-! A scalar blocking assignment can be replayed from any coherent state
carrying the same scalar view.  This is the success-transfer receipt needed by
the state-side active-region runner. -/
theorem CoreMemDesign.combStmtViewRefines_blocking
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssign n value) = true) :
    E.CombStmtViewRefines env (.blockingAssign n value) := by
  intro st₁ st₂ view₁ view₂ st₂' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  simp only [CoreMemDesign.combBodyB, Bool.and_eq_true] at hbody
  obtain ⟨htarget, hexpr⟩ := hbody
  simp only [CoreMemDesign.combExprBE, CoreMemDesign.combExprB, Bool.and_eq_true] at hexpr
  obtain ⟨⟨⟨hcall, hmem⟩, htest⟩, hflat⟩ := hexpr
  have hcall' : PExpr.hasFunctionCall value = false := by simpa using hcall
  have hmem' : PExpr.hasMemoryRead value = false := by simpa using hmem
  have htest' : PExpr.hasTestPlusargs value = false := by simpa using htest
  cases hw : E.scalarTarget n with
  | none => simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel, hw] at h₂
  | some width =>
      have hvalueEq := CoreMemDesign.evalExprLocals_mem_congr_of_pure
        (E := E) (env := env) (st₁ := st₁) (st₂ := st₂) (ctx := some width)
        hm₁ hm₂ hview hmem' hcall'
      simp [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel,
        hw, htest'] at h₂
      obtain ⟨_, a, ha, hst₂, hview₂', _⟩ := h₂
      have hvalue₁ : E.evalExprLocals env E.elems st₁ (some width) [] value = .ok a := by
        rw [hvalueEq]
        exact ha
      have h₁ : E.execCombStmtAtView env E.elems st₁ view₁
          (.blockingAssign n value) =
          .ok (E.setScalarState st₁ n a, SvState.set view₁ n a) :=
        CoreMemDesign.execCombStmtAtView_blocking_scalar
          (hlocal := rfl) (hlocals := rfl) hw htest' hvalue₁
      refine ⟨E.setScalarState st₁ n a, SvState.set view₁ n a, ?_, ?_⟩
      · exact h₁
      · simpa [hviews] using hview₂'

/-! The parser-native scalar-target form delegates exactly to the scalar
blocking assignment executor; this preserves the source-shaped node. -/
theorem CoreMemDesign.combStmtViewRefines_blockingL_ident
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssignL (.ident n) value) = true) :
    E.CombStmtViewRefines env (.blockingAssignL (.ident n) value) := by
  have hblock : E.combBodyB (.blockingAssign n value) = true := by
    simpa [CoreMemDesign.combBodyB, CoreMemDesign.combTargetB] using hbody
  intro st₁ st₂ view₁ view₂ st₂' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂
  have h₂' : E.execCombStmtAtView env E.elems st₂ view₂
      (.blockingAssign n value) = .ok (st₂', view₂') := by
    simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using h₂
  obtain ⟨st₁', view₁', h₁', hview'⟩ :=
    CoreMemDesign.combStmtViewRefines_blocking hblock
      st₁ st₂ view₁ view₂ st₂' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₂'
  refine ⟨st₁', view₁', ?_, hview'⟩
  simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using h₁'

theorem CoreMemDesign.combStmtAtViewStable_blocking
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssign n value) = true) :
    E.CombStmtAtViewStable env (.blockingAssign n value) := by
  intro st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂' hc₁ hc₂ hm₁ hm₂ hv₁ hv₂ hview h₁ h₂
  exact (CoreMemDesign.execCombStmtAtView_blocking_frame hc₁ hc₂ hm₁ hm₂ hview
    (by rw [hv₁, hv₂, hview]) hbody h₁ h₂).2

theorem CoreMemDesign.combStmtViewCongr_blocking
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssign n value) = true) :
    E.CombStmtViewCongr env (.blockingAssign n value) := by
  intro st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₁ h₂
  exact (CoreMemDesign.execCombStmtAtView_blocking_frame hc₁ hc₂ hm₁ hm₂ hview hviews hbody h₁ h₂).2

theorem CoreMemDesign.combStmtViewCongr_blockingL_ident
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssignL (.ident n) value) = true) :
    E.CombStmtViewCongr env (.blockingAssignL (.ident n) value) := by
  have hblock : E.combBodyB (.blockingAssign n value) = true := by
    simpa [CoreMemDesign.combBodyB, CoreMemDesign.combTargetB] using hbody
  intro st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₁ h₂
  have h₁' : E.execCombStmtAtView env E.elems st₁ view₁
      (.blockingAssign n value) = .ok (st₁', view₁') := by
    simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using h₁
  have h₂' : E.execCombStmtAtView env E.elems st₂ view₂
      (.blockingAssign n value) = .ok (st₂', view₂') := by
    simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using h₂
  exact (CoreMemDesign.execCombStmtAtView_blocking_frame hc₁ hc₂ hm₁ hm₂ hview hviews hblock h₁' h₂').2

theorem CoreMemDesign.combIfBranch_result_early
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    {st : CoreMemState} {locals : SvState} {result : Option PStmt}
    (h : E.combIfBranch env E.elems st locals cond yes no = .ok result) :
    result = some yes ∨ result = no := by
  unfold CoreMemDesign.combIfBranch at h
  by_cases ht : PExpr.hasTestPlusargs cond = true
  · simp only [ht] at h
    cases he : E.evalRuntimeExpr env E.elems st (some 1) cond with
    | timeout => simp [he] at h
    | unsupported msg => simp [he] at h
    | ok cv =>
        simp only [he, Res.ok_bind, Res.pure_eq] at h
        by_cases hcv : cv.condTrue = true
        · simp [hcv] at h
          exact Or.inl h.symm
        · simp [hcv] at h
          exact Or.inr h.symm
  · simp only [ht] at h
    cases he : E.evalExprLocals env E.elems st (some 1) locals cond with
    | timeout => simp [he] at h
    | unsupported msg => simp [he] at h
    | ok cv =>
        simp only [he, Res.ok_bind, Res.pure_eq] at h
        by_cases hcv : cv.condTrue = true
        · simp [hcv] at h
          exact Or.inl h.symm
        · simp [hcv] at h
          exact Or.inr h.symm

/-! Branch congruence uses the parser-native read set, including flat-cell reads. -/
theorem CoreMemDesign.combStmtViewCongr_if
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    (hne : E.elems ≠ []) (hcond : CoreMemDesign.combExprB cond = true)
    (hyes : E.CombStmtViewCongr env yes)
    (hno : ∀ stmt, no = some stmt → E.CombStmtViewCongr env stmt) :
    E.CombStmtViewCongr env (.ifStmt cond yes no) := by
  intro st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₁ h₂
  simp only [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] at h₁ h₂
  cases hb₁ : E.combIfBranch env E.elems st₁ [] cond yes no with
  | timeout => simp [hb₁] at h₁
  | unsupported msg => simp [hb₁] at h₁
  | ok branch₁ =>
      have hbranch : E.combIfBranch env E.elems st₁ [] cond yes no =
          E.combIfBranch env E.elems st₂ [] cond yes no := by
        exact CoreMemDesign.combIfBranch_congr_of_pure hview hne hcond
      have hb₂ : E.combIfBranch env E.elems st₂ [] cond yes no = .ok branch₁ := by
        rw [← hbranch, hb₁]
      simp only [hb₁, hb₂, Res.ok_bind] at h₁ h₂
      cases branch₁ with
      | none =>
          simp only [Res.ok.injEq, Prod.mk.injEq] at h₁ h₂
          obtain ⟨rfl, rfl, rfl⟩ := h₁
          obtain ⟨rfl, rfl, rfl⟩ := h₂
          exact hviews
      | some stmt =>
          simp [hb₁] at h₁
          simp [hb₂] at h₂
          obtain ⟨locals₁, h₁⟩ := h₁
          obtain ⟨locals₂, h₂⟩ := h₂
          have hchild₁ : E.execCombStmtAtView env E.elems st₁ view₁ stmt =
              .ok (st₁', view₁') := by
            have h₁' := CoreMemDesign.execCombStmtFuel_succ_of_ok h₁
            simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using
              (show ∃ x, E.execCombStmtFuel env E.elems st₁ view₁ [] 4096 stmt =
                .ok (st₁', view₁', x) from ⟨locals₁, h₁'⟩)
          have hchild₂ : E.execCombStmtAtView env E.elems st₂ view₂ stmt =
              .ok (st₂', view₂') := by
            have h₂' := CoreMemDesign.execCombStmtFuel_succ_of_ok h₂
            simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using
              (show ∃ x, E.execCombStmtFuel env E.elems st₂ view₂ [] 4096 stmt =
                .ok (st₂', view₂', x) from ⟨locals₂, h₂'⟩)
          rcases CoreMemDesign.combIfBranch_result_early hb₁ with hyes' | hno'
          · have hstmt : stmt = yes := Option.some.inj hyes'
            subst stmt
            exact hyes st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂'
              hc₁ hc₂ hm₁ hm₂ hview hviews hchild₁ hchild₂
          · exact hno stmt hno'.symm st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂'
              hc₁ hc₂ hm₁ hm₂ hview hviews hchild₁ hchild₂

theorem CoreMemDesign.combStmtViewCongr_block_single
    {E : CoreMemDesign} {env : IEnv} {stmt : PStmt}
    (hstmt : E.CombStmtViewCongr env stmt) :
    E.CombStmtViewCongr env (.block [stmt]) := by
  intro st₁ st₂ view₁ view₂ st₁' st₂' view₁' view₂' hc₁ hc₂ hm₁ hm₂ hview hviews h₁ h₂
  simp only [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel,
    CoreMemDesign.execCombStmtsFuel, Res.bind_eq_ok] at h₁ h₂
  obtain ⟨mid₁, hs₁, hr₁⟩ := h₁
  obtain ⟨mid₂, hs₂, hr₂⟩ := h₂
  obtain ⟨mid₁', hs₁, hmid₁⟩ := hs₁
  obtain ⟨mid₂', hs₂, hmid₂⟩ := hs₂
  have hmidEq₁ : mid₁' = mid₁ := by
    rcases mid₁' with ⟨a₁, b₁, c₁⟩
    rcases mid₁ with ⟨a₂, b₂, c₂⟩
    simp_all
  have hmidEq₂ : mid₂' = mid₂ := by
    rcases mid₂' with ⟨a₁, b₁, c₁⟩
    rcases mid₂ with ⟨a₂, b₂, c₂⟩
    simp_all
  subst mid₁'
  subst mid₂'
  obtain ⟨midSt₁, midView₁, midLocals₁⟩ := mid₁
  obtain ⟨midSt₂, midView₂, midLocals₂⟩ := mid₂
  have hchild₁ : E.execCombStmtAtView env E.elems st₁ view₁ stmt =
      .ok (midSt₁, midView₁) := by
    have hs₁' := CoreMemDesign.execCombStmtFuel_succ_of_ok hs₁
    have hs₁'' := CoreMemDesign.execCombStmtFuel_succ_of_ok hs₁'
    simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using
      (show ∃ x, E.execCombStmtFuel env E.elems st₁ view₁ [] 4096 stmt =
        .ok (midSt₁, midView₁, x) from ⟨midLocals₁, hs₁''⟩)
  have hchild₂ : E.execCombStmtAtView env E.elems st₂ view₂ stmt =
      .ok (midSt₂, midView₂) := by
    have hs₂' := CoreMemDesign.execCombStmtFuel_succ_of_ok hs₂
    have hs₂'' := CoreMemDesign.execCombStmtFuel_succ_of_ok hs₂'
    simpa [CoreMemDesign.execCombStmtAtView, CoreMemDesign.execCombStmtFuel] using
      (show ∃ x, E.execCombStmtFuel env E.elems st₂ view₂ [] 4096 stmt =
        .ok (midSt₂, midView₂, x) from ⟨midLocals₂, hs₂''⟩)
  have hmidView := hstmt st₁ st₂ view₁ view₂ midSt₁ midSt₂ midView₁ midView₂
    hc₁ hc₂ hm₁ hm₂ hview hviews hchild₁ hchild₂
  simp only [CoreMemDesign.execCombStmtsFuel, Res.ok.injEq, Prod.mk.injEq] at hr₁ hr₂
  obtain ⟨rfl, rfl, rfl⟩ := hr₁
  obtain ⟨rfl, rfl, rfl⟩ := hr₂
  exact hmidView

/-- The public view executor is the fixed-fuel, empty-local-frame wrapper around
the source-shaped statement executor.  A statement coherence receipt therefore
applies directly to any successful `execCombStmtAtView` run. -/
theorem CoreMemDesign.execCombStmtAtView_coherent_of_stmt
    {E : CoreMemDesign} {env : IEnv} {body : PStmt}
    (hstmt : E.CombStmtCoherent env body)
    {st : CoreMemState} {view : SvState} {st' : CoreMemState} {view' : SvState}
    (hc : E.Coherent st) (hm : E.MemCoherent st.memory)
    (h : E.execCombStmtAtView env E.elems st view body = .ok (st', view')) :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  unfold CoreMemDesign.execCombStmtAtView at h
  cases hrun : E.execCombStmtFuel env E.elems st view [] 4096 body with
  | timeout => simp [hrun] at h
  | unsupported msg => simp [hrun] at h
  | ok result =>
      simp only [hrun, Res.ok_bind, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨st0, view0, locals0⟩ := result
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hstmt 4096 st view [] st0 view0 locals0 hc hm hrun

/-- The state reconstructed from a view is coherent.  This is the state-side
entry point for the view runner; it uses the ordinary `storeFromView` typing
theorem and the cache projection equation, not a second evaluator. -/
theorem CoreMemDesign.combStateOfView_coherent (E : CoreMemDesign) (v : SvState) :
    E.Coherent (E.combStateOfView v) := by
  unfold CoreMemDesign.combStateOfView
  refine { store := rfl, size := ?_, typed := ?_ }
  · simp [CoreMemDesign.scalarCacheOf]
  · apply Elab.typed_congr_decls
      (fun j hj => (E.scalarStore_cacheOf (E.storeFromView v) j hj).symm)
    exact E.typed_storeFromView v

/-! The comb-process runner only changes state through an admitted source
statement.  This induction is the process-level hand lemma needed by the
active-region profile: scheduling readiness may skip a process, while a
successful execution is discharged by the statement receipt above. -/
theorem CoreMemDesign.runCombAt_coherent_of_each
    {E : CoreMemDesign} {before current : CoreMemState} {beforeView currentView : SvState}
    {index : Nat} {procs : List CoreMemProc} {st' : CoreMemState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hc : E.Coherent current) (hm : E.MemCoherent current.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (h : E.runCombAt before beforeView current currentView index procs = .ok st') :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  induction procs generalizing index current currentView st' with
  | nil =>
      simp only [CoreMemDesign.runCombAt, Res.ok.injEq] at h
      subst h
      exact ⟨hc, hm⟩
  | cons p rest ih =>
      have hrest : ∀ q ∈ rest, match q with
          | .comb body => E.CombStmtCoherent E.env body
          | .latch _ => False
          | _ => True := by
        intro q hq
        exact hproc q (by simp [hq])
      cases p with
      | comb body =>
          have hb := hproc (.comb body) (by simp)
          simp only [CoreMemDesign.runCombAt] at h
          by_cases hagg : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember = true
          · simp [hagg] at h
            cases he : E.execCombStmtAtView E.env E.elems current currentView body with
            | timeout => simp [he] at h
            | unsupported msg => simp [he] at h
            | ok result =>
                obtain ⟨after, afterView⟩ := result
                rw [he] at h
                have hcoh := CoreMemDesign.execCombStmtAtView_coherent_of_stmt (E := E) hb hc hm he
                have hcompact := E.compactScalar_view hnd h4 hcoh.1 afterView
                rcases h with ⟨a, b, hab, hnext⟩
                cases hab
                exact ih (index := index + 1)
                  (current := E.compactScalar after afterView)
                  (currentView := afterView) (st' := st') hcompact.2
                  (by rw [E.compactScalar_memory]; exact hcoh.2) hrest hnext
          · simp [hagg] at h
            cases hr : E.readChangedAt before current beforeView currentView index
                (coreMemCombExternalReadExprs body) with
            | timeout => simp [hr] at h
            | unsupported msg => simp [hr] at h
            | ok ready =>
                cases ready with
                | false =>
                    simp [hr] at h
                    exact ih (index := index + 1) (current := current) (currentView := currentView)
                      (st' := st') hc hm hrest h
                | true =>
                    simp [hagg, hr] at h
                    cases he : E.execCombStmtAtView E.env E.elems current currentView body with
                    | timeout => simp [he] at h
                    | unsupported msg => simp [he] at h
                    | ok result =>
                        obtain ⟨after, afterView⟩ := result
                        rw [he] at h
                        have hcoh := CoreMemDesign.execCombStmtAtView_coherent_of_stmt (E := E) hb hc hm he
                        have hcompact := E.compactScalar_view hnd h4 hcoh.1 afterView
                        rcases h with ⟨a, b, hab, hnext⟩
                        cases hab
                        exact ih (index := index + 1)
                          (current := E.compactScalar after afterView)
                          (currentView := afterView) (st' := st') hcompact.2
                          (by rw [E.compactScalar_memory]; exact hcoh.2) hrest hnext
      | primitive kind name =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | assign target value =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | edge f =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | initial body =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | implicit body =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | event events body =>
          simp only [CoreMemDesign.runCombAt] at h
          exact ih (index := index + 1) (current := current) (currentView := currentView)
            (st' := st') hc hm hrest h
      | latch body =>
          have hbad := hproc (.latch body) (by simp)
          simp at hbad
      | unsupported kind text =>
          simp [CoreMemDesign.runCombAt] at h

theorem CoreMemDesign.runCombAt_view_congr_of_each
    {E : CoreMemDesign}
    {before₁ before₂ current₁ current₂ : CoreMemState}
    {beforeView₁ beforeView₂ currentView₁ currentView₂ : SvState}
    {index : Nat} {procs : List CoreMemProc}
    {st₁' st₂' : CoreMemState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbeforeC₁ : E.Coherent before₁) (hbeforeC₂ : E.Coherent before₂)
    (hbeforeM₁ : E.MemCoherent before₁.memory) (hbeforeM₂ : E.MemCoherent before₂.memory)
    (hcurrentC₁ : E.Coherent current₁) (hcurrentC₂ : E.Coherent current₂)
    (hcurrentM₁ : E.MemCoherent current₁.memory) (hcurrentM₂ : E.MemCoherent current₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hcurrent : E.scalar.view current₁.scalar = E.scalar.view current₂.scalar)
    (hbeforeView : beforeView₁ = beforeView₂) (hcurrentView : currentView₁ = currentView₂)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
      | .latch _ => False
      | _ => True)
    (h₁ : E.runCombAt before₁ beforeView₁ current₁ currentView₁ index procs = .ok st₁')
    (h₂ : E.runCombAt before₂ beforeView₂ current₂ currentView₂ index procs = .ok st₂') :
    E.scalar.view st₁'.scalar = E.scalar.view st₂'.scalar ∧
      E.Coherent st₁' ∧ E.Coherent st₂' ∧ E.MemCoherent st₁'.memory ∧ E.MemCoherent st₂'.memory := by
  induction procs generalizing index current₁ current₂ currentView₁ currentView₂ st₁' st₂' with
  | nil =>
      simp only [CoreMemDesign.runCombAt, Res.ok.injEq] at h₁ h₂
      obtain rfl := h₁
      obtain rfl := h₂
      exact ⟨hcurrent, hcurrentC₁, hcurrentC₂, hcurrentM₁, hcurrentM₂⟩
  | cons p rest ih =>
      have hrest : ∀ q ∈ rest, match q with
          | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
          | .latch _ => False
          | _ => True := by
        intro q hq
        exact hproc q (by simp [hq])
      cases p with
      | comb body =>
          have hb := hproc (.comb body) (by simp)
          simp only [CoreMemDesign.runCombAt] at h₁ h₂
          by_cases hagg : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember = true
          · simp only [hagg] at h₁ h₂
            cases he₁ : E.execCombStmtAtView E.env E.elems current₁ currentView₁ body with
            | timeout => simp [he₁] at h₁
            | unsupported msg => simp [he₁] at h₁
            | ok result₁ =>
                cases he₂ : E.execCombStmtAtView E.env E.elems current₂ currentView₂ body with
                | timeout => simp [he₂] at h₂
                | unsupported msg => simp [he₂] at h₂
                | ok result₂ =>
                    obtain ⟨after₁, afterView₁⟩ := result₁
                    obtain ⟨after₂, afterView₂⟩ := result₂
                    simp only [he₁, he₂, Res.ok_bind] at h₁ h₂
                    have hstable := hb.2 current₁ current₂ currentView₁ currentView₂
                      after₁ after₂ afterView₁ afterView₂ hcurrentC₁ hcurrentC₂
                      hcurrentM₁ hcurrentM₂ hcurrent hcurrentView he₁ he₂
                    have hcoh₁ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                      (E := E) hb.1 hcurrentC₁ hcurrentM₁ he₁
                    have hcoh₂ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                      (E := E) hb.1 hcurrentC₂ hcurrentM₂ he₂
                    have hcompact₁ := E.compactScalar_view hnd h4 hcoh₁.1 afterView₁
                    have hcompact₂ := E.compactScalar_view hnd h4 hcoh₂.1 afterView₂
                    exact ih (index := index + 1)
                      (current₁ := E.compactScalar after₁ afterView₁)
                      (current₂ := E.compactScalar after₂ afterView₂)
                      (currentView₁ := afterView₁) (currentView₂ := afterView₂)
                      (st₁' := st₁') (st₂' := st₂') hcompact₁.2 hcompact₂.2
                      (by rw [E.compactScalar_memory]; exact hcoh₁.2)
                      (by rw [E.compactScalar_memory]; exact hcoh₂.2)
                      (by rw [hcompact₁.1, hcompact₂.1, hstable])
                      hstable hrest h₁ h₂
          · have hagg' : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember = false := by
              cases hv : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember <;> simp_all
            simp only [hagg', Bool.false_eq_true, ↓reduceIte] at h₁ h₂
            have hready := hread
              (b₁ := before₁) (b₂ := before₂) (c₁ := current₁) (c₂ := current₂)
              (bv₁ := beforeView₁) (bv₂ := beforeView₂) (cv₁ := currentView₁) (cv₂ := currentView₂)
              (i := index) (body := body)
              hbeforeC₁ hbeforeC₂ hbeforeM₁ hbeforeM₂
              hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hbefore hcurrent hbeforeView hcurrentView
            cases hr₁ : E.readChangedAt before₁ current₁ beforeView₁ currentView₁ index
                (coreMemCombExternalReadExprs body) with
            | timeout => simp [hr₁] at h₁
            | unsupported msg => simp [hr₁] at h₁
            | ok ready₁ =>
                have hr₂ : E.readChangedAt before₂ current₂ beforeView₂ currentView₂ index
                    (coreMemCombExternalReadExprs body) = .ok ready₁ := by
                  rw [← hready, hr₁]
                cases ready₁ with
                | false =>
                    simp only [hr₁, hr₂, Bool.not_false, ↓reduceIte] at h₁ h₂
                    exact ih (index := index + 1) (current₁ := current₁) (current₂ := current₂)
                      (currentView₁ := currentView₁) (currentView₂ := currentView₂)
                      (st₁' := st₁') (st₂' := st₂') hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂
                      hcurrent hcurrentView hrest h₁ h₂
                | true =>
                    simp only [hr₁, hr₂, Bool.not_true, ↓reduceIte, Res.ok_bind] at h₁ h₂
                    cases he₁ : E.execCombStmtAtView E.env E.elems current₁ currentView₁ body with
                    | timeout => simp [he₁] at h₁
                    | unsupported msg => simp [he₁] at h₁
                    | ok result₁ =>
                        cases he₂ : E.execCombStmtAtView E.env E.elems current₂ currentView₂ body with
                        | timeout => simp [he₂] at h₂
                        | unsupported msg => simp [he₂] at h₂
                        | ok result₂ =>
                            simp only [he₁, he₂, Res.ok_bind, Res.ok.injEq] at h₁ h₂
                            obtain ⟨after₁, afterView₁⟩ := result₁
                            obtain ⟨after₂, afterView₂⟩ := result₂
                            have hstable := hb.2 current₁ current₂ currentView₁ currentView₂
                              after₁ after₂ afterView₁ afterView₂ hcurrentC₁ hcurrentC₂
                              hcurrentM₁ hcurrentM₂ hcurrent hcurrentView he₁ he₂
                            have hcoh₁ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                              (E := E) hb.1 hcurrentC₁ hcurrentM₁ he₁
                            have hcoh₂ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                              (E := E) hb.1 hcurrentC₂ hcurrentM₂ he₂
                            have hcompact₁ := E.compactScalar_view hnd h4 hcoh₁.1 afterView₁
                            have hcompact₂ := E.compactScalar_view hnd h4 hcoh₂.1 afterView₂
                            simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
                            exact ih (index := index + 1)
                              (current₁ := E.compactScalar after₁ afterView₁)
                              (current₂ := E.compactScalar after₂ afterView₂)
                              (currentView₁ := afterView₁) (currentView₂ := afterView₂)
                              (st₁' := st₁') (st₂' := st₂') hcompact₁.2 hcompact₂.2
                              (by rw [E.compactScalar_memory]; exact hcoh₁.2)
                              (by rw [E.compactScalar_memory]; exact hcoh₂.2)
                              (by rw [hcompact₁.1, hcompact₂.1, hstable])
                              hstable hrest h₁ h₂
      | primitive kind name | assign target value | edge _ | initial _ | implicit _ | event _ _ =>
          simp only [CoreMemDesign.runCombAt] at h₁ h₂
          exact ih (index := index + 1) (current₁ := current₁) (current₂ := current₂)
            (currentView₁ := currentView₁) (currentView₂ := currentView₂)
            (st₁' := st₁') (st₂' := st₂') hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂
            hcurrent hcurrentView hrest h₁ h₂
      | latch body =>
          have hbad := hproc (.latch body) (by simp)
          simp at hbad
      | unsupported kind text =>
          simp [CoreMemDesign.runCombAt] at h₁

theorem CoreMemDesign.runCombAt_of_view_success_of_each
    {E : CoreMemDesign}
    {before₁ before₂ current₁ current₂ : CoreMemState}
    {beforeView₁ beforeView₂ currentView₁ currentView₂ : SvState}
    {index : Nat} {procs : List CoreMemProc} {st₂' : CoreMemState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbeforeC₁ : E.Coherent before₁) (hbeforeC₂ : E.Coherent before₂)
    (hbeforeM₁ : E.MemCoherent before₁.memory) (hbeforeM₂ : E.MemCoherent before₂.memory)
    (hcurrentC₁ : E.Coherent current₁) (hcurrentC₂ : E.Coherent current₂)
    (hcurrentM₁ : E.MemCoherent current₁.memory) (hcurrentM₂ : E.MemCoherent current₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hcurrent : E.scalar.view current₁.scalar = E.scalar.view current₂.scalar)
    (hbeforeView : beforeView₁ = beforeView₂) (hcurrentView : currentView₁ = currentView₂)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {body : PStmt} {i : Nat},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewRefines E.env body
      | .latch _ => False
      | _ => True)
    (h₂ : E.runCombAt before₂ beforeView₂ current₂ currentView₂ index procs = .ok st₂') :
    ∃ st₁', E.runCombAt before₁ beforeView₁ current₁ currentView₁ index procs = .ok st₁' ∧
      E.scalar.view st₁'.scalar = E.scalar.view st₂'.scalar ∧
      E.Coherent st₁' ∧ E.MemCoherent st₁'.memory := by
  induction procs generalizing index current₁ current₂ currentView₁ currentView₂ st₂' with
  | nil =>
      simp only [CoreMemDesign.runCombAt, Res.ok.injEq] at h₂
      obtain rfl := h₂
      exact ⟨current₁, rfl, hcurrent, hcurrentC₁, hcurrentM₁⟩
  | cons p rest ih =>
      have hrest : ∀ q ∈ rest, match q with
          | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewRefines E.env body
          | .latch _ => False
          | _ => True := by
        intro q hq
        exact hproc q (by simp [hq])
      cases p with
      | comb body =>
          have hb := hproc (.comb body) (by simp)
          simp only [CoreMemDesign.runCombAt] at h₂
          by_cases hagg : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember = true
          · simp only [hagg] at h₂
            cases he₂ : E.execCombStmtAtView E.env E.elems current₂ currentView₂ body with
            | timeout => simp [he₂] at h₂
            | unsupported msg => simp [he₂] at h₂
            | ok result₂ =>
                obtain ⟨after₂, afterView₂⟩ := result₂
                simp only [he₂, Res.ok_bind] at h₂
                obtain ⟨after₁, afterView₁, he₁, hview₁⟩ := hb.2
                  current₁ current₂ currentView₁ currentView₂ after₂ afterView₂
                  hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hcurrent hcurrentView he₂
                have hcoh₁ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                  (E := E) hb.1 hcurrentC₁ hcurrentM₁ he₁
                have hcoh₂ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                  (E := E) hb.1 hcurrentC₂ hcurrentM₂ he₂
                have hcompact₁ := E.compactScalar_view hnd h4 hcoh₁.1 afterView₁
                have hcompact₂ := E.compactScalar_view hnd h4 hcoh₂.1 afterView₂
                obtain ⟨st₁', hrun₁, hview₁', hcoh₁', hm₁'⟩ := ih
                  (index := index + 1)
                  (current₁ := E.compactScalar after₁ afterView₁)
                  (current₂ := E.compactScalar after₂ afterView₂)
                  (currentView₁ := afterView₁) (currentView₂ := afterView₂) (st₂' := st₂')
                  hcompact₁.2 hcompact₂.2
                  (by rw [E.compactScalar_memory]; exact hcoh₁.2)
                  (by rw [E.compactScalar_memory]; exact hcoh₂.2)
                  (by rw [hcompact₁.1, hcompact₂.1, hview₁]) hview₁ hrest h₂
                refine ⟨st₁', ?_, hview₁', hcoh₁', hm₁'⟩
                simpa [CoreMemDesign.runCombAt, hagg, he₁] using hrun₁
          · have hagg' : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember = false := by
              cases hv : (coreMemCombExternalReadExprs body).any PExpr.hasAggregateMember <;> simp_all
            simp only [hagg', Bool.false_eq_true, ↓reduceIte] at h₂
            have hready := hread
              (b₁ := before₁) (b₂ := before₂) (c₁ := current₁) (c₂ := current₂)
              (bv₁ := beforeView₁) (bv₂ := beforeView₂) (cv₁ := currentView₁) (cv₂ := currentView₂)
              (i := index) (body := body)
              hbeforeC₁ hbeforeC₂ hbeforeM₁ hbeforeM₂
              hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hbefore hcurrent hbeforeView hcurrentView
            cases hr₂ : E.readChangedAt before₂ current₂ beforeView₂ currentView₂ index
                (coreMemCombExternalReadExprs body) with
            | timeout => simp [hr₂] at h₂
            | unsupported msg => simp [hr₂] at h₂
            | ok ready₂ =>
                have hr₁ : E.readChangedAt before₁ current₁ beforeView₁ currentView₁ index
                    (coreMemCombExternalReadExprs body) = .ok ready₂ := by
                  rw [hready, hr₂]
                cases ready₂ with
                | false =>
                    simp only [hr₁, hr₂, Bool.not_false, ↓reduceIte] at h₂
                    have htail := ih (index := index + 1) (current₁ := current₁) (current₂ := current₂)
                      (currentView₁ := currentView₁) (currentView₂ := currentView₂) (st₂' := st₂')
                      hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hcurrent hcurrentView hrest h₂
                    simpa [CoreMemDesign.runCombAt, hagg', hr₁] using htail
                | true =>
                    simp only [hr₂, Bool.not_true, ↓reduceIte, Res.ok_bind] at h₂
                    cases he₂ : E.execCombStmtAtView E.env E.elems current₂ currentView₂ body with
                    | timeout => simp [he₂] at h₂
                    | unsupported msg => simp [he₂] at h₂
                    | ok result₂ =>
                        simp only [he₂, Res.ok_bind] at h₂
                        obtain ⟨after₂, afterView₂⟩ := result₂
                        obtain ⟨after₁, afterView₁, he₁, hview₁⟩ := hb.2
                          current₁ current₂ currentView₁ currentView₂ after₂ afterView₂
                          hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hcurrent hcurrentView he₂
                        have hcoh₁ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                          (E := E) hb.1 hcurrentC₁ hcurrentM₁ he₁
                        have hcoh₂ := CoreMemDesign.execCombStmtAtView_coherent_of_stmt
                          (E := E) hb.1 hcurrentC₂ hcurrentM₂ he₂
                        have hcompact₁ := E.compactScalar_view hnd h4 hcoh₁.1 afterView₁
                        have hcompact₂ := E.compactScalar_view hnd h4 hcoh₂.1 afterView₂
                        simp only [Bool.false_eq_true, ↓reduceIte] at h₂
                        obtain ⟨st₁', hrun₁, hview₁', hcoh₁', hm₁'⟩ := ih
                          (index := index + 1)
                          (current₁ := E.compactScalar after₁ afterView₁)
                          (current₂ := E.compactScalar after₂ afterView₂)
                          (currentView₁ := afterView₁) (currentView₂ := afterView₂) (st₂' := st₂')
                          hcompact₁.2 hcompact₂.2
                          (by rw [E.compactScalar_memory]; exact hcoh₁.2)
                          (by rw [E.compactScalar_memory]; exact hcoh₂.2)
                          (by rw [hcompact₁.1, hcompact₂.1, hview₁]) hview₁ hrest h₂
                        refine ⟨st₁', ?_, hview₁', hcoh₁', hm₁'⟩
                        simpa [CoreMemDesign.runCombAt, hr₁, he₁] using hrun₁
      | primitive kind name | assign target value | edge _ | initial _ | implicit _ | event _ _ =>
          simp only [CoreMemDesign.runCombAt] at h₂
          exact ih (index := index + 1) (current₁ := current₁) (current₂ := current₂)
            (currentView₁ := currentView₁) (currentView₂ := currentView₂) (st₂' := st₂')
            hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hcurrent hcurrentView hrest h₂
      | latch body =>
          have hbad := hproc (.latch body) (by simp)
          simp at hbad
      | unsupported kind text =>
          simp [CoreMemDesign.runCombAt] at h₂

theorem CoreMemDesign.runCombPass_view_congr_of_each
    {E : CoreMemDesign}
    {before₁ before₂ current₁ current₂ : CoreMemState}
    {beforeView₁ beforeView₂ currentView₁ currentView₂ : SvState}
    {procs : List CoreMemProc} {st₁' st₂' : CoreMemState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbeforeC₁ : E.Coherent before₁) (hbeforeC₂ : E.Coherent before₂)
    (hbeforeM₁ : E.MemCoherent before₁.memory) (hbeforeM₂ : E.MemCoherent before₂.memory)
    (hcurrentC₁ : E.Coherent current₁) (hcurrentC₂ : E.Coherent current₂)
    (hcurrentM₁ : E.MemCoherent current₁.memory) (hcurrentM₂ : E.MemCoherent current₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hcurrent : E.scalar.view current₁.scalar = E.scalar.view current₂.scalar)
    (hbeforeView : beforeView₁ = beforeView₂) (hcurrentView : currentView₁ = currentView₂)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {body : PStmt} {i : Nat},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
      | .latch _ => False
      | _ => True)
    (h₁ : E.runCombPass before₁ current₁ procs = .ok st₁')
    (h₂ : E.runCombPass before₂ current₂ procs = .ok st₂') :
    E.scalar.view st₁'.scalar = E.scalar.view st₂'.scalar ∧
      E.Coherent st₁' ∧ E.Coherent st₂' ∧ E.MemCoherent st₁'.memory ∧ E.MemCoherent st₂'.memory := by
  unfold CoreMemDesign.runCombPass at h₁ h₂
  exact E.runCombAt_view_congr_of_each
    (beforeView₁ := E.scalar.view before₁.scalar)
    (beforeView₂ := E.scalar.view before₂.scalar)
    (currentView₁ := E.scalar.view current₁.scalar)
    (currentView₂ := E.scalar.view current₂.scalar)
    (index := 0)
    hnd h4 hbeforeC₁ hbeforeC₂ hbeforeM₁ hbeforeM₂
    hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hbefore hcurrent hbefore hcurrent
    hread
    hproc h₁ h₂

theorem CoreMemDesign.runCombPass_view_independent_of_state
    {E : CoreMemDesign}
    {before₁ before₂ current₁ current₂ : CoreMemState}
    {beforeView currentView : SvState} {procs : List CoreMemProc}
    {st₁' st₂' : CoreMemState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbeforeC₁ : E.Coherent before₁) (hbeforeC₂ : E.Coherent before₂)
    (hbeforeM₁ : E.MemCoherent before₁.memory) (hbeforeM₂ : E.MemCoherent before₂.memory)
    (hcurrentC₁ : E.Coherent current₁) (hcurrentC₂ : E.Coherent current₂)
    (hcurrentM₁ : E.MemCoherent current₁.memory) (hcurrentM₂ : E.MemCoherent current₂.memory)
    (hbefore : E.scalar.view before₁.scalar = E.scalar.view before₂.scalar)
    (hcurrent : E.scalar.view current₁.scalar = E.scalar.view current₂.scalar)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
      | .latch _ => False
      | _ => True)
    (h₁ : E.runCombAt before₁ beforeView current₁ currentView 0 procs = .ok st₁')
    (h₂ : E.runCombAt before₂ beforeView current₂ currentView 0 procs = .ok st₂') :
    E.scalar.view st₁'.scalar = E.scalar.view st₂'.scalar := by
  exact (E.runCombAt_view_congr_of_each
    (beforeView₁ := beforeView) (beforeView₂ := beforeView)
    (currentView₁ := currentView) (currentView₂ := currentView) (index := 0)
    hnd h4 hbeforeC₁ hbeforeC₂ hbeforeM₁ hbeforeM₂
    hcurrentC₁ hcurrentC₂ hcurrentM₁ hcurrentM₂ hbefore hcurrent rfl rfl
    hread
    hproc h₁ h₂).1

theorem CoreMemDesign.runCombQuiesce_view_refines_of_each
    {E : CoreMemDesign} {limit : Nat}
    {before current : CoreMemState} {beforeView currentView : SvState}
    {procs : List CoreMemProc} {st' : CoreMemState} {v' : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hbeforeC : E.Coherent before) (hcurrentC : E.Coherent current)
    (hbeforeM : E.MemCoherent before.memory) (hcurrentM : E.MemCoherent current.memory)
    (hbeforeView : beforeView = E.scalar.view before.scalar)
    (hcurrentView : currentView = E.scalar.view current.scalar)
    (hmatBefore : E.matV beforeView = beforeView)
    (hmatCurrent : E.matV currentView = currentView)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
      | .latch _ => False
      | _ => True)
    (hstate : E.runCombQuiesce limit before current procs = .ok st')
    (hview : E.runCombQuiesceV limit beforeView currentView procs = .ok v') :
    E.scalar.view st'.scalar = v' := by
  induction limit generalizing before current beforeView currentView st' v' with
  | zero =>
      simp [CoreMemDesign.runCombQuiesce, CoreMemDesign.runCombQuiesceV] at hstate
  | succ n ih =>
      simp only [CoreMemDesign.runCombQuiesce, CoreMemDesign.runCombQuiesceV] at hstate hview
      cases hp : E.runCombPass before current procs with
      | timeout => simp [hp] at hstate
      | unsupported msg => simp [hp] at hstate
      | ok next =>
          cases hvp : E.runCombPassV beforeView currentView procs with
          | timeout => simp [hvp] at hview
          | unsupported msg => simp [hvp] at hview
          | ok nextView =>
              have hp' : E.runCombAt before (E.scalar.view before.scalar) current
                  (E.scalar.view current.scalar) 0 procs = .ok next := by
                simpa [CoreMemDesign.runCombPass] using hp
              have hnext := E.runCombAt_coherent_of_each hnd h4 hcurrentC hcurrentM
                (by
                  intro p hp
                  cases p with
                  | comb body => exact (hproc (.comb body) hp).1
                  | latch body => exact False.elim (hproc (.latch body) hp)
                  | primitive kind name width => trivial
                  | assign target value => trivial
                  | edge f => trivial
                  | initial body => trivial
                  | implicit body => trivial
                  | event events body => trivial
                  | unsupported kind text => trivial) hp'
              have hrunV : ∃ nextState,
                  E.runCombAt (E.combStateOfView beforeView) beforeView
                    (E.combStateOfView currentView) currentView 0 procs = .ok nextState ∧
                  E.scalar.view nextState.scalar = nextView := by
                cases hrv : E.runCombAt (E.combStateOfView beforeView) beforeView
                    (E.combStateOfView currentView) currentView 0 procs with
                | timeout => simp [CoreMemDesign.runCombPassV, CoreMemDesign.runCombAtV, hrv] at hvp
                | unsupported msg => simp [CoreMemDesign.runCombPassV, CoreMemDesign.runCombAtV, hrv] at hvp
                | ok nextState =>
                    exact ⟨nextState, by simpa [hrv], by
                      simpa [CoreMemDesign.runCombPassV, CoreMemDesign.runCombAtV, hrv] using hvp⟩
              obtain ⟨nextState, hrv, hvp'⟩ := hrunV
              have hnextState := E.runCombAt_coherent_of_each hnd h4
                (E.combStateOfView_coherent currentView)
                (by simpa [CoreMemDesign.combStateOfView] using hm0)
                (by
                  intro p hp
                  cases p with
                  | comb body => exact (hproc (.comb body) hp).1
                  | latch body => exact False.elim (hproc (.latch body) hp)
                  | primitive kind name width => trivial
                  | assign target value => trivial
                  | edge f => trivial
                  | initial body => trivial
                  | implicit body => trivial
                  | event events body => trivial
                  | unsupported kind text => trivial)
                hrv
              have hp'' : E.runCombAt before beforeView current currentView 0 procs = .ok next := by
                simpa [hbeforeView, hcurrentView] using hp'
              have hpass := E.runCombPass_view_independent_of_state
                (before₁ := before) (before₂ := E.combStateOfView beforeView)
                (current₁ := current) (current₂ := E.combStateOfView currentView)
                (beforeView := beforeView) (currentView := currentView)
                hnd h4 hbeforeC (E.combStateOfView_coherent beforeView)
                hbeforeM (by simpa [CoreMemDesign.combStateOfView] using hm0)
                hcurrentC (E.combStateOfView_coherent currentView)
                hcurrentM (by simpa [CoreMemDesign.combStateOfView] using hm0)
                (by rw [E.combStateOfView_view, ← hbeforeView, hmatBefore])
                (by rw [E.combStateOfView_view, ← hcurrentView, hmatCurrent])
                hread hproc hp'' hrv
              simp only [hp, hvp, Res.ok_bind] at hstate hview
              cases heq : E.scalar.view before.scalar == E.scalar.view next.scalar with
              | true =>
                  have heqv : (beforeView == nextView) = true := by
                    rw [beq_iff_eq]
                    rw [hbeforeView, ← hvp', ← hpass]
                    exact beq_iff_eq.mp heq
                  simp only [heq, heqv, ↓reduceIte, Res.ok.injEq] at hstate hview
                  obtain rfl := hstate
                  exact hpass.trans (hvp'.trans hview)
              | false =>
                  have heqv : (beforeView == nextView) = false := by
                    apply beq_eq_false_iff_ne.mpr
                    intro heqv
                    apply beq_eq_false_iff_ne.mp heq
                    rw [← hbeforeView, heqv, ← hvp', ← hpass]
                  simp only [heq, heqv, Bool.false_eq_true, ↓reduceIte] at hstate hview
                  have hmatNext : E.matV nextView = nextView := by
                    rw [← hvp']
                    exact CoreMemDesign.matV_view hnd h4 hnextState.1.typed
                  have hnextView : nextView = E.scalar.view next.scalar :=
                    hvp'.symm.trans hpass.symm
                  exact ih (before := current) (current := next)
                    (beforeView := currentView) (currentView := nextView)
                    (st' := st') (v' := v') hcurrentC hnext.1 hcurrentM hnext.2
                    hcurrentView hnextView hmatCurrent hmatNext hstate hview

/-! The reverse direction is the hand-usable entry point for a comb-aware
slot proof: a successful view pass reconstructs the retained-state pass, rather
than merely being a projection of a state run. -/
theorem CoreMemDesign.runCombQuiesce_of_view_success_of_each
    {E : CoreMemDesign} {limit : Nat}
    {before current : CoreMemState} {beforeView currentView : SvState}
    {procs : List CoreMemProc} {v' : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hbeforeC : E.Coherent before) (hcurrentC : E.Coherent current)
    (hbeforeM : E.MemCoherent before.memory) (hcurrentM : E.MemCoherent current.memory)
    (hbeforeView : beforeView = E.scalar.view before.scalar)
    (hcurrentView : currentView = E.scalar.view current.scalar)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewRefines E.env body
      | .latch _ => False
      | _ => True)
    (hview : E.runCombQuiesceV limit beforeView currentView procs = .ok v') :
    ∃ st', E.runCombQuiesce limit before current procs = .ok st' ∧
      E.scalar.view st'.scalar = v' ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  induction limit generalizing before current beforeView currentView v' with
  | zero =>
      simp [CoreMemDesign.runCombQuiesceV] at hview
  | succ n ih =>
      simp only [CoreMemDesign.runCombQuiesceV, CoreMemDesign.runCombQuiesce] at hview
      cases hvp : E.runCombPassV beforeView currentView procs with
      | timeout => simp [hvp] at hview
      | unsupported msg => simp [hvp] at hview
      | ok nextView =>
          have hvp' : E.runCombAtV beforeView beforeView currentView currentView 0 procs = .ok nextView := by
            simpa [CoreMemDesign.runCombPassV] using hvp
          cases hrv : E.runCombAt (E.combStateOfView beforeView) beforeView
              (E.combStateOfView currentView) currentView 0 procs with
          | timeout => simp [CoreMemDesign.runCombPassV, CoreMemDesign.runCombAtV, hrv] at hvp'
          | unsupported msg => simp [CoreMemDesign.runCombPassV, CoreMemDesign.runCombAtV, hrv] at hvp'
          | ok nextState =>
              simp only [CoreMemDesign.runCombAtV, hrv, Res.ok_bind, Res.ok.injEq] at hvp'
              have hrun := E.runCombAt_of_view_success_of_each
                (beforeView₁ := E.scalar.view before.scalar) (beforeView₂ := beforeView)
                (currentView₁ := E.scalar.view current.scalar) (currentView₂ := currentView)
                (st₂' := nextState)
                hnd h4 hbeforeC (E.combStateOfView_coherent beforeView)
                hbeforeM (by simpa [CoreMemDesign.combStateOfView] using hm0)
                hcurrentC (E.combStateOfView_coherent currentView)
                hcurrentM (by simpa [CoreMemDesign.combStateOfView] using hm0)
                (by
                  rw [hbeforeView]
                  calc
                    E.scalar.view before.scalar = E.matV (E.scalar.view before.scalar) :=
                      (E.matV_view hnd h4 hbeforeC.typed).symm
                    _ = E.scalar.view (E.combStateOfView (E.scalar.view before.scalar)).scalar :=
                      (E.combStateOfView_view).symm)
                (by
                  rw [hcurrentView]
                  calc
                    E.scalar.view current.scalar = E.matV (E.scalar.view current.scalar) :=
                      (E.matV_view hnd h4 hcurrentC.typed).symm
                    _ = E.scalar.view (E.combStateOfView (E.scalar.view current.scalar)).scalar :=
                      (E.combStateOfView_view).symm)
                hbeforeView.symm hcurrentView.symm hread hproc hrv
              obtain ⟨next, hnext, hnextView, hnextC, hnextM⟩ := hrun
              have hnext' : E.runCombPass before current procs = .ok next := by
                simpa [CoreMemDesign.runCombPass] using hnext
              simp only [hvp, Res.ok_bind] at hview
              cases heq : beforeView == nextView with
              | true =>
                  simp only [heq, ↓reduceIte, Res.ok.injEq] at hview
                  obtain rfl := hview
                  have heq' : (E.scalar.view before.scalar == E.scalar.view next.scalar) = true := by
                    apply beq_iff_eq.mpr
                    exact hbeforeView.symm.trans ((beq_iff_eq.mp heq).trans
                      (hnextView.trans hvp').symm)
                  have hrun : E.runCombQuiesce (n + 1) before current procs = .ok next := by
                    simp only [CoreMemDesign.runCombQuiesce, hnext', heq', ↓reduceIte, Res.ok_bind,
                      Res.pure_eq]
                  exact ⟨next, hrun, hnextView.trans hvp', hnextC, hnextM⟩
              | false =>
                  simp only [heq, Bool.false_eq_true, ↓reduceIte] at hview
                  have hnextView' : nextView = E.scalar.view next.scalar := hvp'.symm.trans hnextView.symm
                  have heq' : (E.scalar.view before.scalar == E.scalar.view next.scalar) = false := by
                    apply beq_eq_false_iff_ne.mpr
                    intro hs
                    apply beq_eq_false_iff_ne.mp heq
                    exact hbeforeView.trans (hs.trans hnextView'.symm)
                  obtain ⟨tail, htail, htailView, htailC, htailM⟩ :=
                    ih (before := current) (current := next)
                    (beforeView := currentView) (currentView := nextView)
                    (v' := v') hcurrentC hnextC hcurrentM hnextM
                    hcurrentView hnextView' hview
                  have hrun : E.runCombQuiesce (n + 1) before current procs = .ok tail := by
                    simp only [CoreMemDesign.runCombQuiesce, hnext', heq', Bool.false_eq_true,
                      ↓reduceIte, Res.ok_bind]
                    exact htail
                  exact ⟨tail, hrun, htailView, htailC, htailM⟩

/-- The process-list coherence receipt specializes to one active-region pass. -/
theorem CoreMemDesign.runCombPass_coherent_of_each
    {E : CoreMemDesign} {before current st' : CoreMemState} {procs : List CoreMemProc}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hc : E.Coherent current) (hm : E.MemCoherent current.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (h : E.runCombPass before current procs = .ok st') :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  unfold CoreMemDesign.runCombPass at h
  exact E.runCombAt_coherent_of_each hnd h4 hc hm hproc h

theorem CoreMemDesign.runCombAt_of_noComb
    {E : CoreMemDesign} {before : CoreMemState} {beforeView : SvState}
    {current : CoreMemState} {currentView : SvState}
    {index : Nat} {procs : List CoreMemProc}
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombAt before beforeView current currentView index procs = .ok current := by
  induction procs generalizing index with
  | nil => rfl
  | cons p rest ih =>
      have hrest : ∀ q ∈ rest, ∀ body, q ≠ .comb body ∧ q ≠ .latch body := by
        intro q hq body
        exact hno q (by simp [hq]) body
      have hrest' : ∀ q ∈ rest, ∀ kind text, q ≠ .unsupported kind text := by
        intro q hq kind text
        exact hconverted q (by simp [hq]) kind text
      cases p with
      | comb body => exact False.elim ((hno (.comb body) (by simp) body).1 rfl)
      | latch body => exact False.elim ((hno (.latch body) (by simp) body).2 rfl)
      | primitive kind name width =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | assign target value =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | edge f =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | initial body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | implicit body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | event events body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (index := index + 1) hrest hrest'
      | unsupported kind text =>
          exact False.elim (hconverted (.unsupported kind text) (by simp) kind text rfl)

theorem CoreMemDesign.runCombPass_of_noComb
    {E : CoreMemDesign} {before current : CoreMemState} {procs : List CoreMemProc}
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombPass before current procs = .ok current := by
  unfold CoreMemDesign.runCombPass
  exact E.runCombAt_of_noComb hno hconverted

theorem CoreMemDesign.runCombQuiesce_of_noComb
    {E : CoreMemDesign} {n : Nat} {before current : CoreMemState}
    {procs : List CoreMemProc}
    (hview : E.scalar.view before.scalar = E.scalar.view current.scalar)
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombQuiesce (n + 1) before current procs = .ok current := by
  induction n generalizing before current with
  | zero =>
      simp [CoreMemDesign.runCombQuiesce, E.runCombPass_of_noComb hno hconverted, hview]
  | succ n ih =>
      simp [CoreMemDesign.runCombQuiesce, E.runCombPass_of_noComb hno hconverted, hview]

/-! The view wrappers expose the same coherent state runs while preserving the
projected scalar view. -/
theorem CoreMemDesign.runCombAtV_coherent_of_each
    {E : CoreMemDesign} {before beforeView current currentView : SvState}
    {index : Nat} {procs : List CoreMemProc} {v' : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (h : E.runCombAtV before beforeView current currentView index procs = .ok v') :
    ∃ st', E.runCombAt (E.combStateOfView beforeView) beforeView
        (E.combStateOfView currentView) currentView index procs = .ok st' ∧
      E.Coherent st' ∧ E.scalar.view st'.scalar = v' := by
  unfold CoreMemDesign.runCombAtV at h
  cases hr : E.runCombAt (E.combStateOfView beforeView) beforeView
      (E.combStateOfView currentView) currentView index procs with
  | timeout => simp [hr] at h
  | unsupported msg => simp [hr] at h
  | ok st' =>
      simp only [hr, Res.ok_bind, Res.ok.injEq] at h
      have hv : E.scalar.view st'.scalar = v' := h
      have hc := E.combStateOfView_coherent currentView
      have hrun := E.runCombAt_coherent_of_each hnd h4 hc
        (by simpa [CoreMemDesign.combStateOfView] using hm0) hproc hr
      exact ⟨st', rfl, hrun.1, hv⟩

theorem CoreMemDesign.runCombPassV_coherent_of_each
    {E : CoreMemDesign} {before current v' : SvState} {procs : List CoreMemProc}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (h : E.runCombPassV before current procs = .ok v') :
    ∃ st', E.runCombAt (E.combStateOfView before) before
        (E.combStateOfView current) current 0 procs = .ok st' ∧
      E.Coherent st' ∧ E.scalar.view st'.scalar = v' := by
  unfold CoreMemDesign.runCombPassV at h
  exact E.runCombAtV_coherent_of_each hnd h4 hm0 hproc h

theorem CoreMemDesign.runCombAtV_of_noComb
    {E : CoreMemDesign} {before beforeView current currentView : SvState}
    {index : Nat} {procs : List CoreMemProc}
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombAtV before beforeView current currentView index procs =
      .ok (E.matV currentView) := by
  unfold CoreMemDesign.runCombAtV
  induction procs generalizing index current currentView with
  | nil =>
      simp only [CoreMemDesign.runCombAt, Res.ok_bind, Res.ok.injEq]
      exact E.combStateOfView_view
  | cons p rest ih =>
      have hrest : ∀ q ∈ rest, ∀ body, q ≠ .comb body ∧ q ≠ .latch body := by
        intro q hq body
        exact hno q (by simp [hq]) body
      have hrest' : ∀ q ∈ rest, ∀ kind text, q ≠ .unsupported kind text := by
        intro q hq kind text
        exact hconverted q (by simp [hq]) kind text
      cases p with
      | comb body =>
          have hbad := hno (.comb body) (by simp) body
          simp at hbad
      | latch body =>
          have hbad := hno (.latch body) (by simp) body
          simp at hbad
      | primitive kind name width =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | assign target value =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | edge f =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | initial body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | implicit body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | event events body =>
          simp only [CoreMemDesign.runCombAt]
          exact ih (current := current) (currentView := currentView) (index := index + 1) hrest hrest'
      | unsupported kind text =>
          have hbad := hconverted (.unsupported kind text) (by simp) kind text
          simp at hbad

theorem CoreMemDesign.runCombPassV_of_noComb
    {E : CoreMemDesign} {before current : SvState} {procs : List CoreMemProc}
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombPassV before current procs = .ok (E.matV current) := by
  unfold CoreMemDesign.runCombPassV
  exact E.runCombAtV_of_noComb hno hconverted

theorem CoreMemDesign.runCombQuiesceV_of_noComb
    {E : CoreMemDesign} {n : Nat} {before current : SvState} {procs : List CoreMemProc}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbefore : E.matV before = before) (hcurrent : E.matV current = current)
    (hno : ∀ p ∈ procs, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ procs, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombQuiesceV (n + 2) before current procs = .ok (E.matV current) := by
  induction n generalizing before current with
  | zero =>
      change (do
        let next ← E.runCombPassV before current procs
        if before == next then .ok next
        else E.runCombQuiesceV 1 current next procs) = .ok (E.matV current)
      rw [E.runCombPassV_of_noComb hno hconverted]
      cases heq : before == E.matV current with
      | true =>
          have hEq : before = E.matV current := beq_iff_eq.mp heq
          simp [hEq]
      | false =>
          have hNe : before ≠ E.matV current := beq_eq_false_iff_ne.mp heq
          simp only [Res.ok_bind, heq, Bool.false_eq_true, ↓reduceIte]
          change (do
            let next ← E.runCombPassV current (E.matV current) procs
            if current == next then .ok next
            else E.runCombQuiesceV 0 (E.matV current) next procs) = .ok (E.matV current)
          rw [E.runCombPassV_of_noComb hno hconverted]
          have hmat : E.matV (E.matV current) = E.matV current :=
            by simpa [hcurrent]
          have hcurEq : current = E.matV current := hcurrent.symm
          have hcur : (current == E.matV current) = true := beq_iff_eq.mpr hcurEq
          simp only [Res.ok_bind, hmat, hcur, ↓reduceIte]
  | succ n ih =>
      change (do
        let next ← E.runCombPassV before current procs
        if before == next then .ok next
        else E.runCombQuiesceV (n + 2) current next procs) = .ok (E.matV current)
      rw [E.runCombPassV_of_noComb hno hconverted]
      cases heq : before == E.matV current with
      | true =>
          have hEq : before = E.matV current := beq_iff_eq.mp heq
          simp [hEq]
      | false =>
          have hNe : before ≠ E.matV current := beq_eq_false_iff_ne.mp heq
          simp only [Res.ok_bind, heq, Bool.false_eq_true, ↓reduceIte]
          have hmat : E.matV (E.matV current) = E.matV current :=
            by simpa [hcurrent]
          simpa [hcurrent, hmat] using
            (ih (before := current) (current := E.matV current)
              hcurrent hmat)

theorem CoreMemDesign.runCombV_of_noComb
    {E : CoreMemDesign} {before current : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbefore : E.matV before = before) (hcurrent : E.matV current = current)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombV before current E.processes.toList = .ok (E.matV current) := by
  unfold CoreMemDesign.runCombV
  exact E.runCombQuiesceV_of_noComb hnd h4 hbefore hcurrent hno hconverted

theorem CoreMemDesign.runCombSettleQuiesceV_of_noComb
    {E : CoreMemDesign} {n : Nat} {mv : MemV} {before current : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbefore : E.matV before = before) (hcurrent : E.matV current = current)
    (hsettled : E.settleV mv current = .ok current)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombSettleQuiesceV (n + 1) mv before current E.processes.toList = .ok current := by
  induction n generalizing before with
  | zero =>
      simp only [CoreMemDesign.runCombSettleQuiesceV,
        E.runCombV_of_noComb hnd h4 hbefore hcurrent hno hconverted, Res.ok_bind]
      rw [hcurrent, hsettled]
      simp
  | succ n ih =>
      simp only [CoreMemDesign.runCombSettleQuiesceV,
        E.runCombV_of_noComb hnd h4 hbefore hcurrent hno hconverted, Res.ok_bind]
      rw [hcurrent, hsettled]
      simp

/-! The view-only quiescence loop preserves a coherent realization of its
returned view.  The materialization premises are explicit because the view
runner compares source-shaped views, while the retained state stores the
scalar view of its coherent state. -/
theorem CoreMemDesign.runCombQuiesceV_coherent_of_each
    {E : CoreMemDesign} {limit : Nat} {before current v' : SvState}
    {procs : List CoreMemProc}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (hbefore : E.matV before = before) (hcurrent : E.matV current = current)
    (h : E.runCombQuiesceV limit before current procs = .ok v') :
    ∃ st', E.Coherent st' ∧ E.scalar.view st'.scalar = v' := by
  induction limit generalizing before current v' with
  | zero =>
      simp [CoreMemDesign.runCombQuiesceV] at h
  | succ n ih =>
      simp only [CoreMemDesign.runCombQuiesceV] at h
      cases hpV : E.runCombPassV before current procs with
      | timeout => simp [hpV] at h
      | unsupported msg => simp [hpV] at h
      | ok nextView =>
          have hpass := E.runCombPassV_coherent_of_each hnd h4 hm0 hproc hpV
          obtain ⟨next, hrun, hnext, hnextView⟩ := hpass
          simp only [hpV, Res.ok_bind] at h
          cases heq : before == nextView with
          | true =>
              simp only [heq, ↓reduceIte, Res.ok.injEq] at h
              obtain rfl := h
              exact ⟨next, hnext, hnextView⟩
          | false =>
              simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
              have hmatNext : E.matV nextView = nextView := by
                rw [← hnextView]
                exact CoreMemDesign.matV_view hnd h4 hnext.typed
              obtain ⟨st', hc', hv'⟩ := ih (before := current) (current := nextView)
                (v' := v') hcurrent hmatNext h
              exact ⟨st', hc', hv'⟩

/-- Arbitrary-limit active-region quiescence preserves coherence.  The limit is
the caller's scheduling budget; no correctness claim depends on choosing the
canonical 4096 wrapper. -/
theorem CoreMemDesign.runCombQuiesce_coherent_of_each
    {E : CoreMemDesign} {limit : Nat} {before current st' : CoreMemState}
    {procs : List CoreMemProc}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hc : E.Coherent current) (hm : E.MemCoherent current.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (h : E.runCombQuiesce limit before current procs = .ok st') :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  induction limit generalizing before current st' with
  | zero =>
      simp [CoreMemDesign.runCombQuiesce] at h
  | succ n ih =>
      simp only [CoreMemDesign.runCombQuiesce] at h
      cases hp : E.runCombPass before current procs with
      | timeout => simp [hp] at h
      | unsupported msg => simp [hp] at h
      | ok next =>
          have hnext := E.runCombPass_coherent_of_each hnd h4 hc hm hproc hp
          simp only [hp, Res.ok_bind] at h
          cases heq : E.scalar.view before.scalar == E.scalar.view next.scalar with
          | true =>
              simp only [heq, ↓reduceIte, Res.ok.injEq] at h
              obtain rfl := h
              exact hnext
          | false =>
              simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
              exact ih (before := current) (current := next) (st' := st')
                hnext.1 hnext.2 h

/-! The topological continuous-assignment predicate is needed by the combined
settle/refinement theorem below; keep its definition before that theorem so
the declaration is available to the elaborator. -/
def CoreMemDesign.topoFrom (E : CoreMemDesign) (idx : Nat) : List CoreMemProc → Bool
  | [] => true
  | p :: rest =>
      (match p with
        | .assign (.ident n) value =>
            if LeanModels.Sv.PExpr.hasMemoryRead value || coreMemHasFlatCellRead E value || LeanModels.Sv.PExpr.hasFunctionCall value then
              match E.scalarWidth? n with
              | some w => (E.readsV E.env E.elems (some w) value).all fun x => !(assignTargets (p :: rest)).contains x
              | none => true
            else
              match E.compiledAssigns[idx]? with
              | some (some c) => c.idents.all fun x => !(assignTargets (p :: rest)).contains x
              | _ => true
        | _ => true) && E.topoFrom (idx + 1) rest

def CoreMemDesign.topoC (E : CoreMemDesign) : Bool := E.topoFrom 0 E.processes.toList

theorem CoreMemDesign.combStmt_coherent_blocking
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssign n value) = true) :
    E.CombStmtCoherent env (.blockingAssign n value) := by
  simp only [CoreMemDesign.combBodyB, Bool.and_eq_true] at hbody
  obtain ⟨htarget, hexpr⟩ := hbody
  simp only [CoreMemDesign.combExprBE, CoreMemDesign.combExprB, Bool.and_eq_true] at hexpr
  obtain ⟨⟨⟨hfc, hmem⟩, htest⟩, hflat⟩ := hexpr
  have htest' : LeanModels.Sv.PExpr.hasTestPlusargs value = false := by simpa using htest
  have hwidth : (E.scalarWidth? n).isSome = true := htarget
  have hcoh : E.CombStmtCoherent env (.blockingAssign n value) := by
    intro fuel st view locals st' view' locals' hc hm h
    cases fuel with
    | zero => simp [CoreMemDesign.execCombStmtFuel] at h
    | succ fuel =>
        simp only [CoreMemDesign.execCombStmtFuel] at h
        cases hl : SvState.lookup locals n with
        | some old =>
            simp only [hl, htest', Bool.false_eq_true, ↓reduceIte, Res.bind_eq_ok] at h
            cases he : E.evalExprLocals env E.elems st (some old.width) locals value with
            | timeout => simp [he] at h
            | unsupported msg => simp [he] at h
            | ok x =>
                simp only [he, Res.ok_bind, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hx, hs, hv', hl'⟩
                cases hs
                rcases hl' with ⟨hvv, _⟩
                cases hv'
                cases hvv
                exact ⟨hc, hm⟩
        | none =>
            cases hw : E.scalarTarget n with
            | none => simp [hl, hw] at h
            | some width =>
                simp only [hl, hw, htest', Bool.false_eq_true, ↓reduceIte, Res.bind_eq_ok] at h
                cases he : E.evalExprLocals env E.elems st (some width) locals value with
                | timeout => simp [he] at h
                | unsupported msg => simp [he] at h
                | ok x =>
                    simp only [he, Res.ok_bind, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨hx, hs, hv', hl'⟩
                    cases hs
                    cases hv'
                    obtain ⟨xid, hxid⟩ := CoreMemDesign.scalarWidth?_some (E := E) (n := n) (by
                      simpa [hw] using hwidth)
                    exact ⟨(CoreMemDesign.setV_spec hc hxid x).2, by
                      rw [E.setScalarState_memory]
                      exact hm⟩
  exact hcoh

/-- A scalar `blockingAssignL` is the parser-native target form of the same
statement rule; its executor delegates to `blockingAssign` exactly. -/
theorem CoreMemDesign.combStmt_coherent_blockingL_ident
    {E : CoreMemDesign} {env : IEnv} {n : String} {value : PExpr}
    (hbody : E.combBodyB (.blockingAssignL (.ident n) value) = true) :
    E.CombStmtCoherent env (.blockingAssignL (.ident n) value) := by
  have hblock : E.combBodyB (.blockingAssign n value) = true := by
    simpa [CoreMemDesign.combBodyB, CoreMemDesign.combTargetB] using hbody
  have hcoh := CoreMemDesign.combStmt_coherent_blocking (E := E) (env := env) hblock
  intro fuel st view locals st' view' locals' hc hm h
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      simp only [CoreMemDesign.execCombStmtFuel] at h
      exact hcoh fuel st view locals st' view' locals' hc hm h


theorem CoreMemDesign.execCombStmtsFuel_coherent_of_each {E : CoreMemDesign} {env : IEnv}
    (body : List PStmt) (hstmt : ∀ stmt ∈ body, E.CombStmtCoherent env stmt) :
    ∀ (fuel : Nat) (st : CoreMemState) (view locals : SvState)
      (st' : CoreMemState) (view' locals' : SvState),
      E.Coherent st → E.MemCoherent st.memory →
      E.execCombStmtsFuel env E.elems st view locals fuel body = .ok (st', view', locals') →
      E.Coherent st' ∧ E.MemCoherent st'.memory := by
  induction body with
  | nil =>
      intro fuel st view locals st' view' locals' hc hm h
      cases fuel with
      | zero => simp [CoreMemDesign.execCombStmtsFuel] at h
      | succ fuel =>
          simp only [CoreMemDesign.execCombStmtsFuel, Res.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hc, hm⟩
  | cons stmt rest ih =>
      intro fuel st view locals st' view' locals' hc hm h
      cases fuel with
      | zero => simp [CoreMemDesign.execCombStmtsFuel] at h
      | succ fuel =>
          simp only [CoreMemDesign.execCombStmtsFuel, Res.bind_eq_ok] at h
          obtain ⟨mid, hs, hr⟩ := h
          obtain ⟨stmid, vmid, lmid⟩ := mid
          obtain ⟨hc', hm'⟩ := hstmt stmt (by simp) fuel st view locals stmid vmid lmid hc hm hs
          exact ih (hstmt := fun s hs => hstmt s (by simp [hs])) fuel stmid vmid lmid st' view' locals' hc' hm' hr

theorem CoreMemDesign.execCombStmtsFuel_viewAligned_of_each {E : CoreMemDesign} {env : IEnv}
    (body : List PStmt)
    (hstmt : ∀ stmt ∈ body,
      E.CombStmtCoherent env stmt ∧ E.CombStmtViewAligned env stmt) :
    ∀ (fuel : Nat) (st : CoreMemState) (view locals : SvState)
      (st' : CoreMemState) (view' locals' : SvState),
      E.Coherent st → E.MemCoherent st.memory → view = E.scalar.view st.scalar →
      E.execCombStmtsFuel env E.elems st view locals fuel body = .ok (st', view', locals') →
      view' = E.scalar.view st'.scalar := by
  induction body with
  | nil =>
      intro fuel st view locals st' view' locals' hc hm hview h
      cases fuel with
      | zero => simp [CoreMemDesign.execCombStmtsFuel] at h
      | succ fuel =>
          simp only [CoreMemDesign.execCombStmtsFuel, Res.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hview
  | cons stmt rest ih =>
      intro fuel st view locals st' view' locals' hc hm hview h
      cases fuel with
      | zero => simp [CoreMemDesign.execCombStmtsFuel] at h
      | succ fuel =>
          simp only [CoreMemDesign.execCombStmtsFuel, Res.bind_eq_ok] at h
          obtain ⟨mid, hs, hr⟩ := h
          obtain ⟨stmid, vmid, lmid⟩ := mid
          have hstmt' := hstmt stmt (by simp)
          have hmidC := hstmt'.1 fuel st view locals stmid vmid lmid hc hm hs
          have hmid := hstmt'.2 fuel st view locals stmid vmid lmid hc hm hview hs
          have htail := ih (hstmt := fun s hs => hstmt s (by simp [hs])) fuel
            stmid vmid lmid st' view' locals' hmidC.1 hmidC.2 hmid hr
          exact htail

theorem CoreMemDesign.execCombStmtFuel_coherent_if
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    (hbranch : ∀ (st : CoreMemState) (locals : SvState) (stmt : PStmt),
      E.combIfBranch env E.elems st locals cond yes no = .ok (some stmt) →
        E.CombStmtCoherent env stmt) :
    E.CombStmtCoherent env (.ifStmt cond yes no) := by
  intro fuel st view locals st' view' locals' hc hm h
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      simp only [CoreMemDesign.execCombStmtFuel] at h
      cases hb : E.combIfBranch env E.elems st locals cond yes no with
      | timeout => simp [hb] at h
      | unsupported msg => simp [hb] at h
      | ok branch =>
          simp only [hb, Res.ok_bind] at h
          cases branch with
          | none =>
              simp only [Res.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hc, hm⟩
          | some stmt =>
              exact hbranch st locals stmt hb fuel st view locals st' view' locals' hc hm h

theorem CoreMemDesign.execCombStmtFuel_coherent_case
    {E : CoreMemDesign} {env : IEnv} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hbranch : ∀ (st : CoreMemState) (locals : SvState) (stmt : PStmt),
      E.combCaseBranch env E.elems st locals subject items default? mode check = .ok (some stmt) →
        E.CombStmtCoherent env stmt) :
    E.CombStmtCoherent env (.caseStmt subject items default? mode check) := by
  intro fuel st view locals st' view' locals' hc hm h
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      simp only [CoreMemDesign.execCombStmtFuel] at h
      cases hb : E.combCaseBranch env E.elems st locals subject items default? mode check with
      | timeout => simp [hb] at h
      | unsupported msg => simp [hb] at h
      | ok branch =>
          simp only [hb, Res.ok_bind] at h
          cases branch with
          | none =>
              simp only [Res.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hc, hm⟩
          | some stmt =>
              exact hbranch st locals stmt hb fuel st view locals st' view' locals' hc hm h

theorem CoreMemDesign.execCombStmtFuel_viewAligned_if
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    (hbranch : ∀ (st : CoreMemState) (locals : SvState) (stmt : PStmt),
      E.combIfBranch env E.elems st locals cond yes no = .ok (some stmt) →
        E.CombStmtViewAligned env stmt) :
    E.CombStmtViewAligned env (.ifStmt cond yes no) := by
  intro fuel st view locals st' view' locals' hc hm hview h
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      simp only [CoreMemDesign.execCombStmtFuel] at h
      cases hb : E.combIfBranch env E.elems st locals cond yes no with
      | timeout => simp [hb] at h
      | unsupported msg => simp [hb] at h
      | ok branch =>
          simp only [hb, Res.ok_bind] at h
          cases branch with
          | none =>
              simp only [Res.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact hview
          | some stmt =>
              exact hbranch st locals stmt hb fuel st view locals st' view' locals' hc hm hview h

theorem CoreMemDesign.execCombStmtFuel_viewAligned_case
    {E : CoreMemDesign} {env : IEnv} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hbranch : ∀ (st : CoreMemState) (locals : SvState) (stmt : PStmt),
      E.combCaseBranch env E.elems st locals subject items default? mode check = .ok (some stmt) →
        E.CombStmtViewAligned env stmt) :
    E.CombStmtViewAligned env (.caseStmt subject items default? mode check) := by
  intro fuel st view locals st' view' locals' hc hm hview h
  cases fuel with
  | zero => simp [CoreMemDesign.execCombStmtFuel] at h
  | succ fuel =>
      simp only [CoreMemDesign.execCombStmtFuel] at h
      cases hb : E.combCaseBranch env E.elems st locals subject items default? mode check with
      | timeout => simp [hb] at h
      | unsupported msg => simp [hb] at h
      | ok branch =>
          simp only [hb, Res.ok_bind] at h
          cases branch with
          | none =>
              simp only [Res.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact hview
          | some stmt =>
              exact hbranch st locals stmt hb fuel st view locals st' view' locals' hc hm hview h

theorem CoreMemDesign.combIfBranch_result
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    {st : CoreMemState} {locals : SvState} {result : Option PStmt}
    (h : E.combIfBranch env E.elems st locals cond yes no = .ok result) :
    result = some yes ∨ result = no := by
  unfold CoreMemDesign.combIfBranch at h
  by_cases ht : PExpr.hasTestPlusargs cond = true
  · simp only [ht] at h
    cases he : E.evalRuntimeExpr env E.elems st (some 1) cond with
    | timeout => simp [he] at h
    | unsupported msg => simp [he] at h
    | ok cv =>
        simp only [he, Res.ok_bind, Res.pure_eq] at h
        by_cases hcv : cv.condTrue = true
        · simp [hcv] at h
          exact Or.inl h.symm
        · simp [hcv] at h
          exact Or.inr h.symm
  · simp only [ht] at h
    cases he : E.evalExprLocals env E.elems st (some 1) locals cond with
    | timeout => simp [he] at h
    | unsupported msg => simp [he] at h
    | ok cv =>
        simp only [he, Res.ok_bind, Res.pure_eq] at h
        by_cases hcv : cv.condTrue = true
        · simp [hcv] at h
          exact Or.inl h.symm
        · simp [hcv] at h
          exact Or.inr h.symm

theorem coreMemSelectCase_result
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {subject : LVec} {mode : CaseMode}
    (items : List (List PExpr × PStmt)) (default? : Option PStmt) (result : Option PStmt) :
    coreMemSelectCase E env elems st subject mode items default? = .ok result →
      (result = none ∨
        (∃ patterns body, (patterns, body) ∈ items ∧ result = some body) ∨
        (∃ body, default? = some body ∧ result = some body)) := by
  induction items with
  | nil =>
      intro h
      simp [coreMemSelectCase] at h
      cases default? with
      | none => exact Or.inl h.symm
      | some body => exact Or.inr (Or.inr ⟨body, rfl, h.symm⟩)
  | cons item rest ih =>
      intro h
      obtain ⟨patterns, body⟩ := item
      simp only [coreMemSelectCase] at h
      cases hv : evalMemExprList E env elems st patterns with
      | timeout => simp [hv] at h
      | unsupported msg => simp [hv] at h
      | ok values =>
          simp only [hv, Res.ok_bind] at h
          split at h
          · have hr : result = some body := by
              simpa only [Res.ok.injEq] using h.symm
            exact Or.inr (Or.inl ⟨patterns, body, by simp, hr⟩)
          · rcases ih h with hnone | hhit | hdefault
            · exact Or.inl hnone
            · exact Or.inr (Or.inl (by
                rcases hhit with ⟨pats, b, hm, hr⟩
                exact ⟨pats, b, by simp [hm], hr⟩))
            · exact Or.inr (Or.inr hdefault)

theorem CoreMemDesign.combCaseBranch_result
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {locals : SvState} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck} {result : Option PStmt}
    (h : E.combCaseBranch env elems st locals subject items default? mode check = .ok result) :
    result = none ∨
      (∃ patterns body, (patterns, body) ∈ items ∧ result = some body) ∨
      (∃ body, default? = some body ∧ result = some body) := by
  unfold CoreMemDesign.combCaseBranch at h
  cases he : E.evalExprLocals env elems st none locals subject with
  | timeout => simp [he] at h
  | unsupported msg => simp [he] at h
  | ok sv =>
      simp only [he, Res.ok_bind] at h
      by_cases hc : check != .none
      · simp [hc] at h
        cases hh : coreMemCaseHits E env elems st sv mode items with
        | timeout => simp [hh] at h
        | unsupported msg => simp [hh] at h
        | ok count =>
            simp only [hh] at h
            by_cases hclaim : caseClaimOk check default?.isSome count = true
            · simp [hclaim] at h
              exact coreMemSelectCase_result items default? result h
            · simp [hclaim] at h
      · simp [hc] at h
        exact coreMemSelectCase_result items default? result h

theorem CoreMemDesign.combStmt_receipts_if_of_children
    {E : CoreMemDesign} {env : IEnv} {cond : PExpr} {yes : PStmt} {no : Option PStmt}
    (hyes : E.CombStmtCoherent env yes ∧ E.CombStmtViewAligned env yes)
    (hno : ∀ stmt, no = some stmt →
      E.CombStmtCoherent env stmt ∧ E.CombStmtViewAligned env stmt) :
    E.CombStmtCoherent env (.ifStmt cond yes no) ∧
      E.CombStmtViewAligned env (.ifStmt cond yes no) := by
  constructor
  · apply CoreMemDesign.execCombStmtFuel_coherent_if
    intro st locals stmt hs
    rcases CoreMemDesign.combIfBranch_result hs with hyes' | hno'
    · cases hyes'
      exact hyes.1
    · exact (hno stmt hno'.symm).1
  · apply CoreMemDesign.execCombStmtFuel_viewAligned_if
    intro st locals stmt hs
    rcases CoreMemDesign.combIfBranch_result hs with hyes' | hno'
    · cases hyes'
      exact hyes.2
    · exact (hno stmt hno'.symm).2

theorem CoreMemDesign.combStmt_receipts_block_of_children
    {E : CoreMemDesign} {env : IEnv} {body : List PStmt}
    (hstmt : ∀ stmt ∈ body,
      E.CombStmtCoherent env stmt ∧ E.CombStmtViewAligned env stmt) :
    E.CombStmtCoherent env (.block body) ∧
      E.CombStmtViewAligned env (.block body) := by
  constructor
  · intro fuel st view locals st' view' locals' hc hm h
    cases fuel with
    | zero => simp [CoreMemDesign.execCombStmtFuel] at h
    | succ fuel =>
        simp only [CoreMemDesign.execCombStmtFuel] at h
        exact CoreMemDesign.execCombStmtsFuel_coherent_of_each body
          (fun stmt hs => (hstmt stmt hs).1) fuel st view locals st' view' locals' hc hm h
  · intro fuel st view locals st' view' locals' hc hm hview h
    cases fuel with
    | zero => simp [CoreMemDesign.execCombStmtFuel] at h
    | succ fuel =>
        simp only [CoreMemDesign.execCombStmtFuel] at h
        exact CoreMemDesign.execCombStmtsFuel_viewAligned_of_each body hstmt
          fuel st view locals st' view' locals' hc hm hview h

theorem CoreMemDesign.combStmt_receipts_case_of_children
    {E : CoreMemDesign} {env : IEnv} {subject : PExpr}
    {items : List (List PExpr × PStmt)} {default? : Option PStmt}
    {mode : CaseMode} {check : CaseCheck}
    (hitem : ∀ patterns stmt, (patterns, stmt) ∈ items →
      E.CombStmtCoherent env stmt ∧ E.CombStmtViewAligned env stmt)
    (hdefault : ∀ stmt, default? = some stmt →
      E.CombStmtCoherent env stmt ∧ E.CombStmtViewAligned env stmt) :
    E.CombStmtCoherent env (.caseStmt subject items default? mode check) ∧
      E.CombStmtViewAligned env (.caseStmt subject items default? mode check) := by
  constructor
  · apply CoreMemDesign.execCombStmtFuel_coherent_case
    intro st locals stmt hs
    rcases CoreMemDesign.combCaseBranch_result hs with hnone | hitem' | hdefault'
    · cases hnone
    · rcases hitem' with ⟨patterns, body, hmem, heq⟩
      exact (Option.some.inj heq) ▸ (hitem patterns body hmem).1
    · rcases hdefault' with ⟨body, hdef, heq⟩
      exact (Option.some.inj heq) ▸ (hdefault body hdef).1
  · apply CoreMemDesign.execCombStmtFuel_viewAligned_case
    intro st locals stmt hs
    rcases CoreMemDesign.combCaseBranch_result hs with hnone | hitem' | hdefault'
    · cases hnone
    · rcases hitem' with ⟨patterns, body, hmem, heq⟩
      exact (Option.some.inj heq) ▸ (hitem patterns body hmem).2
    · rcases hdefault' with ⟨body, hdef, heq⟩
      exact (Option.some.inj heq) ▸ (hdefault body hdef).2

mutual

/-- An edge body of nonblocking writes to whole signals only (under `if`, `case`, blocks): it reads one view and
issues updates of whole declared signals. -/
def _root_.LeanModels.Sv.PStmt.nbaWhole : PStmt → Bool
  | .nbaAssign _ _ => true
  | .nbaAssignL (.ident _) _ => true
  | .ifStmt _ y n => PStmt.nbaWhole y && PStmt.optNbaWhole n
  | .block body => PStmt.listNbaWhole body
  | .caseStmt _ items d _ _ => PStmt.itemsNbaWhole items && PStmt.optNbaWhole d
  | _ => false
termination_by structural s => s

/-- `nbaWhole` of an optional statement. -/
def _root_.LeanModels.Sv.PStmt.optNbaWhole : Option PStmt → Bool
  | none => true
  | some s => PStmt.nbaWhole s
termination_by structural o => o

/-- `nbaWhole` of a list. -/
def _root_.LeanModels.Sv.PStmt.listNbaWhole : List PStmt → Bool
  | [] => true
  | s :: ss => PStmt.nbaWhole s && PStmt.listNbaWhole ss
termination_by structural xs => xs

/-- `nbaWhole` of the arms of a `case`. -/
def _root_.LeanModels.Sv.PStmt.itemsNbaWhole : List (List PExpr × PStmt) → Bool
  | [] => true
  | (_, b) :: rest => PStmt.nbaWhole b && PStmt.itemsNbaWhole rest
termination_by structural xs => xs

end

/-- A process whose edge body (if it is an edge process) is `nbaWhole`. -/
def CoreMemProc.nbaWholeP : CoreMemProc → Bool
  | .edge f => f.body.nbaWhole
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.nbaWhole
      | none => true
  | _ => true

/-! Memory-aware NBA admission.  The existing `nbaWhole` predicate covers
whole scalar writes.  This companion admits one-rank memory-element writes and
the procedural loops whose body has only those nonblocking writes. -/
mutual
def _root_.LeanModels.Sv.PStmt.nbaMemory : PStmt → Bool
  | .nbaAssignL (.arrayElem _ [_]) _ => true
  | .ifStmt _ y n => PStmt.nbaMemory y && PStmt.optNbaMemory n
  | .block body => PStmt.listNbaMemory body
  | .caseStmt _ items d _ _ => PStmt.itemsNbaMemory items && PStmt.optNbaMemory d
  | .forLoop _ _ _ _ body => PStmt.loopNbaMemory body
  | _ => false
termination_by structural s => s

def _root_.LeanModels.Sv.PStmt.optNbaMemory : Option PStmt → Bool
  | none => true
  | some s => PStmt.nbaMemory s
termination_by structural o => o

def _root_.LeanModels.Sv.PStmt.listNbaMemory : List PStmt → Bool
  | [] => true
  | s :: ss => PStmt.nbaMemory s && PStmt.listNbaMemory ss
termination_by structural xs => xs

def _root_.LeanModels.Sv.PStmt.itemsNbaMemory : List (List PExpr × PStmt) → Bool
  | [] => true
  | (_, b) :: rest => PStmt.nbaMemory b && PStmt.itemsNbaMemory rest
termination_by structural xs => xs

def _root_.LeanModels.Sv.PStmt.loopNbaMemory : PStmt → Bool
  | .nbaAssignL (.arrayElem _ [_]) _ => true
  | .ifStmt _ y n => PStmt.loopNbaMemory y && PStmt.optLoopNbaMemory n
  | .block body => PStmt.listLoopNbaMemory body
  | .caseStmt _ items d _ _ => PStmt.itemsLoopNbaMemory items && PStmt.optLoopNbaMemory d
  | _ => false
termination_by structural s => s

def _root_.LeanModels.Sv.PStmt.optLoopNbaMemory : Option PStmt → Bool
  | none => true
  | some s => PStmt.loopNbaMemory s
termination_by structural o => o

def _root_.LeanModels.Sv.PStmt.listLoopNbaMemory : List PStmt → Bool
  | [] => true
  | s :: ss => PStmt.loopNbaMemory s && PStmt.listLoopNbaMemory ss
termination_by structural xs => xs

def _root_.LeanModels.Sv.PStmt.itemsLoopNbaMemory : List (List PExpr × PStmt) → Bool
  | [] => true
  | (_, b) :: rest => PStmt.loopNbaMemory b && PStmt.itemsLoopNbaMemory rest
termination_by structural xs => xs
end

def CoreMemProc.nbaMemoryP : CoreMemProc → Bool
  | .edge f => f.body.nbaMemory
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.nbaMemory
      | none => true
  | _ => true

def CoreMemProc.nbaEdgeP (p : CoreMemProc) : Bool := p.nbaWholeP || p.nbaMemoryP

/-! A procedural memory loop's body is in the evaluator's loop-body profile.
    The statement is about `loopNbaMemory`, which excludes nested loops. -/
mutual
theorem PStmt.loopNbaMemory_loopBodyB : ∀ (s : PStmt), s.loopNbaMemory = true → s.loopBodyB = true
  | .nbaAssignL (.arrayElem _ indices) _, h => by
      cases indices with
      | nil => simp [PStmt.loopNbaMemory] at h
      | cons _ rest =>
          cases rest with
          | nil => simp [PStmt.loopNbaMemory, PStmt.loopBodyB]
          | cons _ _ => simp [PStmt.loopNbaMemory] at h
  | .ifStmt _ y n, h => by
      simp only [PStmt.loopNbaMemory, Bool.and_eq_true] at h
      simp only [PStmt.loopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.loopNbaMemory_loopBodyB y h.1, PStmt.optLoopNbaMemory_loopBodyB n h.2⟩
  | .block body, h => by
      simp only [PStmt.loopNbaMemory] at h
      simpa [PStmt.loopBodyB] using PStmt.listLoopNbaMemory_loopBodyB body h
  | .caseStmt _ items d _ _, h => by
      simp only [PStmt.loopNbaMemory, Bool.and_eq_true] at h
      simp only [PStmt.loopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.itemsLoopNbaMemory_loopBodyB items h.1, PStmt.optLoopNbaMemory_loopBodyB d h.2⟩
  | .nbaAssign .., h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.ident _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.bitSel _ _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.partSel _ _ _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.arrayPart _ _ _ _ _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.aggregateMember _ _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .nbaAssignL (.concat _) _, h => by simp [PStmt.loopNbaMemory] at h
  | .blockingAssign .., h => by simp [PStmt.loopNbaMemory] at h
  | .blockingAssignL .., h => by simp [PStmt.loopNbaMemory] at h
  | .forLoop .., h => by simp [PStmt.loopNbaMemory] at h
  | .localDecl .., h => by simp [PStmt.loopNbaMemory] at h
  | .automaticDecl .., h => by simp [PStmt.loopNbaMemory] at h
  | .unsupported .., h => by simp [PStmt.loopNbaMemory] at h

theorem PStmt.optLoopNbaMemory_loopBodyB : ∀ (o : Option PStmt),
    PStmt.optLoopNbaMemory o = true → PStmt.optLoopBodyB o = true
  | none, _ => rfl
  | some s, h => by
      simpa [PStmt.optLoopNbaMemory, PStmt.optLoopBodyB] using PStmt.loopNbaMemory_loopBodyB s h

theorem PStmt.listLoopNbaMemory_loopBodyB : ∀ (xs : List PStmt),
    PStmt.listLoopNbaMemory xs = true → PStmt.listLoopBodyB xs = true
  | [], _ => rfl
  | s :: ss, h => by
      simp only [PStmt.listLoopNbaMemory, Bool.and_eq_true] at h
      simp only [PStmt.listLoopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.loopNbaMemory_loopBodyB s h.1, PStmt.listLoopNbaMemory_loopBodyB ss h.2⟩

theorem PStmt.itemsLoopNbaMemory_loopBodyB : ∀ (xs : List (List PExpr × PStmt)),
    PStmt.itemsLoopNbaMemory xs = true → PStmt.itemsLoopBodyB xs = true
  | [], _ => rfl
  | (_, s) :: ss, h => by
      simp only [PStmt.itemsLoopNbaMemory, Bool.and_eq_true] at h
      simp only [PStmt.itemsLoopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.loopNbaMemory_loopBodyB s h.1, PStmt.itemsLoopNbaMemory_loopBodyB ss h.2⟩
end

def CoreMemDesign.oblEdgeOrderMemory (E : CoreMemDesign) : Bool :=
  let edges := E.processes.toList.filter CoreMemProc.isEdge
  decide (edges.length ≤ 1) || E.processes.toList.all CoreMemProc.nbaEdgeP

theorem CoreMemProc.nbaWholeP_of_edge? {p : CoreMemProc} {f : CoreMemEdge} (h : p.edge? = some f) :
    p.nbaWholeP = f.body.nbaWhole := by
  cases p with
  | edge g =>
      simp only [CoreMemProc.edge?, Option.some.injEq] at h
      subst h
      rfl
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemProc.nbaWholeP, h]
  | _ => exact absurd h (by simp [CoreMemProc.edge?])

theorem CoreMemProc.nbaWholeP_of_none {p : CoreMemProc} (h : p.edge? = none) : p.nbaWholeP = true := by
  cases p with
  | edge g => exact absurd h (by simp [CoreMemProc.edge?])
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemProc.nbaWholeP, h]
  | _ => rfl

/-- The names the processes drive, process by process. -/
def CoreMemDesign.driven (E : CoreMemDesign) : List String := E.processes.toList.flatMap CoreMemProc.targets

/-- The input ports' names. -/
def CoreMemDesign.inputNamesL (E : CoreMemDesign) : List String :=
  E.scalar.decls.toList.filterMap fun dc => if dc.isInput then some dc.name else none

/-- One driver per signal: the names the processes drive are pairwise distinct. -/
def CoreMemDesign.oblDrivers (E : CoreMemDesign) : Bool := E.driven.Nodup

/-! ## Source-shaped packed partial-driver geometry

These predicates describe the certificate consumed by the future partial-driver
route.  They are ordinary finite-width facts, not a second evaluator: a window
is a half-open `[lo, lo + width)` interval in one packed signal. -/

abbrev PackedWindow := Nat × Nat

def packedWindowDisjoint (a b : PackedWindow) : Prop :=
  a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

def packedWindowInRange (width : Nat) (window : PackedWindow) : Prop :=
  window.1 + window.2 ≤ width

structure CoreMemDesign.PartialDriverCertificate (E : CoreMemDesign) where
  root : String
  width : Nat
  windows : List PackedWindow
  rootWidth : E.scalarWidth? root = some width
  nonempty : ∀ window ∈ windows, 0 < window.2
  inRange : ∀ window ∈ windows, packedWindowInRange width window
  disjoint : windows.Pairwise packedWindowDisjoint

def CoreMemProc.partialDriverRoot? : CoreMemProc → Option String
  | .assign (.bitSel root _) _ => some root
  | _ => none

theorem CoreMemProc.partialDriverRoot?_assign_bitSel {root : String} {index value : PExpr} :
    CoreMemProc.partialDriverRoot? (.assign (.bitSel root index) value) = some root := by
  rfl

theorem CoreMemProc.partialDriverRoot?_none_of_ident {root : String} {value : PExpr} :
    CoreMemProc.partialDriverRoot? (.assign (.ident root) value) = none := by
  rfl

theorem packedWindowDisjoint_symm {a b : PackedWindow}
    (h : packedWindowDisjoint a b) : packedWindowDisjoint b a := by
  rcases h with h | h <;> simp [packedWindowDisjoint, h]

/-- No process drives an input or the clock. -/
def CoreMemDesign.oblNoInputWrite (E : CoreMemDesign) (clk : String) : Bool :=
  E.driven.all fun t => !E.inputNamesL.contains t && t != clk

/-- No process reads the clock. -/
def CoreMemDesign.oblNoClockRead (E : CoreMemDesign) (clk : String) : Bool :=
  E.processes.toList.all fun p => !p.reads.contains clk

/-- An asynchronous reset is an input port other than the clock. -/
def CoreMemDesign.oblReset (E : CoreMemDesign) (clk : String) : Bool :=
  E.processes.toList.all fun p => match p.reset? with
    | none => true
    | some r => E.inputNamesL.contains r && r != clk

/-- The edge order is irrelevant: at most one edge process, or every edge body nonblocking to whole signals
(`edgesV_perm`). -/
def CoreMemDesign.oblEdgeOrder (E : CoreMemDesign) : Bool :=
  let edges := E.processes.toList.filter CoreMemProc.isEdge
  decide (edges.length ≤ 1) || E.processes.toList.all CoreMemProc.nbaWholeP

theorem CoreMemDesign.oblEdgeOrderMemory_of_oblEdgeOrder {E : CoreMemDesign}
    (h : E.oblEdgeOrder = true) : E.oblEdgeOrderMemory = true := by
  simp only [CoreMemDesign.oblEdgeOrder, CoreMemDesign.oblEdgeOrderMemory,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by
      simp only [List.all_eq_true] at h
      simp only [List.all_eq_true]
      intro i hi
      simp only [CoreMemProc.nbaEdgeP, Bool.or_eq_true]
      exact Or.inl (h i hi))

/-- No expression of a process holds a node ingestion kept unconverted. -/
def CoreMemDesign.oblConverted (E : CoreMemDesign) : Bool :=
  E.processes.toList.all fun p => p.unconverted.isEmpty

theorem CoreMemDesign.oblConverted_noUnsupported {E : CoreMemDesign}
    (h : E.oblConverted = true) :
    ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text := by
  have hconv : ∀ (i : Nat) (hi : i < E.processes.size), E.processes[i].unconverted = [] := by
    simpa [CoreMemDesign.oblConverted] using h
  intro p hp kind text hbad
  subst p
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  rw [Array.getElem?_toList] at hi
  have hidx : i < E.processes.size := by
    by_cases hidx : i < E.processes.size
    · exact hidx
    · have hnone := Array.getElem?_eq_none (xs := E.processes) (i := i) (by omega)
      rw [hnone] at hi
      simp at hi
  have hempty := hconv i hidx
  have hget : E.processes[i] = .unsupported kind text := by
    simpa [Array.getElem?_eq_getElem hidx] using hi
  simpa [hget, CoreMemProc.unconverted] using hempty

/-- The clock is an input port. -/
def CoreMemDesign.oblClockInput (E : CoreMemDesign) (clk : String) : Bool :=
  E.inputNamesL.contains clk

/-- No process drives an input port. -/
def CoreMemDesign.oblInputsUndriven (E : CoreMemDesign) : Bool := E.driven.all fun t => !E.inputNamesL.contains t

/-- Every event source is a one-bit input port. -/
def CoreMemDesign.oblSources (E : CoreMemDesign) : Bool := E.sources.all fun s => E.inputPorts.contains (s, 1)

/-- A process reads no event source as data, except an edge process its own asynchronous reset. -/
def CoreMemProc.sourceReadOk (srcs : List String) : CoreMemProc → Bool
  | .assign _ v => (PExpr.sigNames v).all fun x => !srcs.contains x
  | .edge f => f.body.readNames.all fun x => !srcs.contains x || f.reset == some x
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some f => f.body.readNames.all fun x => !srcs.contains x || f.reset == some x
      | none => true
  | _ => true

/-- No process reads an event source as data, except an edge process its own asynchronous reset. -/
def CoreMemDesign.oblNoSourceRead (E : CoreMemDesign) : Bool :=
  E.processes.toList.all (CoreMemProc.sourceReadOk E.sources)

/-! Source-shaped admission for procedural combinational processes.  This is
kept separate from `hasComb`: presence is not admission, and an unsafe or
unconverted body must remain a loud refusal. -/
def CoreMemDesign.oblComb (E : CoreMemDesign) : Bool :=
  E.processes.toList.all fun p =>
    match p with
    | .comb body => E.combProcOkIB body
    | .latch _ => false
    | .unsupported _ _ => false
    | _ => true

theorem CoreMemDesign.oblComb_spec {E : CoreMemDesign} (h : E.oblComb = true) :
    ∀ p ∈ E.processes.toList, match p with
      | .comb body => E.combProcOkIB body = true
      | .latch _ => False
      | .unsupported _ _ => False
      | _ => True := by
  simp only [CoreMemDesign.oblComb, List.all_eq_true] at h
  intro p hp
  cases p with
  | comb body => simpa using h (.comb body) hp
  | latch body => have := h (.latch body) hp; simp at this
  | primitive kind name width => trivial
  | assign target value => trivial
  | edge f => trivial
  | initial body => trivial
  | implicit body => trivial
  | event events body => trivial
  | unsupported kind text => have := h (.unsupported kind text) hp; simp at this

theorem CoreMemDesign.oblComb_of_noComb {E : CoreMemDesign} (h : E.hasComb = false)
    (hconverted : ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text) :
    E.oblComb = true := by
  simp only [CoreMemDesign.oblComb, List.all_eq_true, CoreMemDesign.hasComb,
    List.any_eq_false] at h ⊢
  intro p hp
  cases p with
  | comb body => have := h (.comb body) hp; simp at this
  | latch body => have := h (.latch body) hp; simp at this
  | primitive kind name width => simp
  | assign target value => simp
  | edge f => simp
  | initial body => simp
  | implicit body => simp
  | event events body => simp
  | unsupported kind text => exact False.elim (hconverted (.unsupported kind text) hp kind text rfl)

/-- **The obligations of the clocked profile, for any number of events**, decided:
* one driver per signal: the base names the processes write are pairwise distinct across processes;
* the continuous assigns in topological source order on the expressions the route evaluates (`topoC`): then one settle
  pass is the fixpoint (`settleV_idem`), so the route's quiesce loop over the region returns that pass's view
  (`settleCanonical_seq`) and no assign is out of date when a slot closes (§4.5, §10.3; the condition U1 violates);
* every event source (every clock, either edge, and every asynchronous reset) is a one-bit input port (`oblSources`)
  and no process drives an input (`oblInputsUndriven`): so no edge is ever caused inside a slot (not across rounds, not
  inside one nonblocking commit, not inside one blocking sequence) and the route's in-slot iteration stops after its
  first round (`slot_noFollowup`);
* no process reads an event source as data, except an edge process its own asynchronous reset (`oblNoSourceRead`):
  with the input discipline (`Separated`) a process woken in an instant reads no signal that moves in it, except the
  reset that woke it (the reason the route's row resolution is the standard's only one, §4.7);
* the edge order is irrelevant: either every edge body writes whole signals with nonblocking assignments only (then
  each body reads the pre-edge view and the queues commit to disjoint signals: `edgesV_perm`) or there is at most one
  edge process (no order to choose: `edgesV_single`); this covers coincident events of several clocks;
* no expression of a process holds a node ingestion kept unconverted (the route refuses it when evaluated).
Under them the route's choices are proved harmless (rule 4's cheap sufficient conditions): its quiesce loops stop after
their first round, and its source order of the edge processes does not change the commit (`edgesV_order`). That
`step` is every legal schedule of a scheduler of §4 is the semantics lane's U3. -/
def CoreMemDesign.seqOblI (E : CoreMemDesign) : Bool :=
  E.oblDrivers && !E.hasComb && E.topoC && E.oblInputsUndriven && E.oblSources && E.oblNoSourceRead &&
    E.oblEdgeOrder && E.oblConverted && !E.regionOrderGuard

/-! Successor obligation for the source-shaped memory NBA rung.  It shares the
    ordinary profile's scalar/source discipline and replaces only the edge
    order bit with the memory-aware admission predicate. -/
def CoreMemDesign.seqOblIM (E : CoreMemDesign) : Bool :=
  E.oblDrivers && !E.hasComb && E.topoC && E.oblInputsUndriven && E.oblSources && E.oblNoSourceRead &&
    E.oblEdgeOrderMemory && E.oblConverted && !E.regionOrderGuard

/-! Comb-aware successors.  The conservative predicates above remain the
compatibility profile; these predicates only admit a procedural comb process
when its source-shaped certificate is present. -/
def CoreMemDesign.seqOblIC (E : CoreMemDesign) : Bool :=
  E.oblDrivers && E.oblComb && E.topoC && E.oblInputsUndriven && E.oblSources && E.oblNoSourceRead &&
    E.oblEdgeOrder && E.oblConverted && !E.regionOrderGuard

def CoreMemDesign.seqOblIMC (E : CoreMemDesign) : Bool :=
  E.oblDrivers && E.oblComb && E.topoC && E.oblInputsUndriven && E.oblSources && E.oblNoSourceRead &&
    E.oblEdgeOrderMemory && E.oblConverted && !E.regionOrderGuard

theorem CoreMemDesign.seqOblIC_spec {E : CoreMemDesign} (h : E.seqOblIC = true) :
    E.oblDrivers = true ∧ E.oblComb = true ∧ E.topoC = true ∧ E.oblInputsUndriven = true ∧
      E.oblSources = true ∧ E.oblNoSourceRead = true ∧ E.oblEdgeOrder = true ∧ E.oblConverted = true := by
  simp [CoreMemDesign.seqOblIC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h.1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem CoreMemDesign.seqOblIC_regionOrderGuard {E : CoreMemDesign}
    (h : E.seqOblIC = true) : E.regionOrderGuard = false := by
  simp [CoreMemDesign.seqOblIC, Bool.and_eq_true] at h
  simpa using h.2

theorem CoreMemDesign.seqOblIMC_spec {E : CoreMemDesign} (h : E.seqOblIMC = true) :
    E.oblDrivers = true ∧ E.oblComb = true ∧ E.topoC = true ∧ E.oblInputsUndriven = true ∧
      E.oblSources = true ∧ E.oblNoSourceRead = true ∧ E.oblEdgeOrderMemory = true ∧
      E.oblConverted = true := by
  simp [CoreMemDesign.seqOblIMC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h.1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem CoreMemDesign.seqOblIMC_regionOrderGuard {E : CoreMemDesign}
    (h : E.seqOblIMC = true) : E.regionOrderGuard = false := by
  simp [CoreMemDesign.seqOblIMC, Bool.and_eq_true] at h
  simpa using h.2

theorem CoreMemDesign.seqOblIM_spec {E : CoreMemDesign} (h : E.seqOblIM = true) :
    E.oblDrivers = true ∧ E.topoC = true ∧ E.oblInputsUndriven = true ∧ E.oblSources = true ∧
      E.oblNoSourceRead = true ∧ E.oblEdgeOrderMemory = true ∧ E.oblConverted = true := by
  simp [CoreMemDesign.seqOblIM, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hcomb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h.1
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem CoreMemDesign.seqOblIM_regionOrderGuard {E : CoreMemDesign}
    (h : E.seqOblIM = true) : E.regionOrderGuard = false := by
  simp [CoreMemDesign.seqOblIM, Bool.and_eq_true] at h
  simpa using h.2

theorem CoreMemDesign.seqOblIM_noComb {E : CoreMemDesign} (h : E.seqOblIM = true) :
    E.hasComb = false := by
  simp [CoreMemDesign.seqOblIM, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hcomb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h.1
  simpa using hcomb

/-- The obligations, one by one. -/
theorem CoreMemDesign.seqOblI_spec {E : CoreMemDesign} (h : E.seqOblI = true) :
    E.oblDrivers = true ∧ E.topoC = true ∧ E.oblInputsUndriven = true ∧ E.oblSources = true ∧
      E.oblNoSourceRead = true ∧ E.oblEdgeOrder = true ∧ E.oblConverted = true := by
  simp [CoreMemDesign.seqOblI, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hcomb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h.1
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem CoreMemDesign.seqOblI_regionOrderGuard {E : CoreMemDesign}
    (h : E.seqOblI = true) : E.regionOrderGuard = false := by
  simp [CoreMemDesign.seqOblI, Bool.and_eq_true] at h
  simpa using h.2

theorem CoreMemDesign.seqOblI_noComb {E : CoreMemDesign} (h : E.seqOblI = true) :
    E.hasComb = false := by
  simp [CoreMemDesign.seqOblI, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hcomb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h.1
  simpa using hcomb

theorem CoreMemDesign.seqOblI_to_seqOblIC {E : CoreMemDesign}
    (h : E.seqOblI = true) : E.seqOblIC = true := by
  have hs := CoreMemDesign.seqOblI_spec h
  have hguard := CoreMemDesign.seqOblI_regionOrderGuard h
  rcases hs with ⟨hdr, htopo, hin, hsrc, hnread, hedge, hconv⟩
  have hconverted := CoreMemDesign.oblConverted_noUnsupported hconv
  have hcomb := CoreMemDesign.oblComb_of_noComb (CoreMemDesign.seqOblI_noComb h) hconverted
  simp [CoreMemDesign.seqOblIC, hcomb, hdr, htopo, hin, hsrc, hnread, hedge, hconv, hguard]

theorem CoreMemDesign.seqOblIM_to_seqOblIMC {E : CoreMemDesign}
    (h : E.seqOblIM = true) : E.seqOblIMC = true := by
  have hs := CoreMemDesign.seqOblIM_spec h
  have hguard := CoreMemDesign.seqOblIM_regionOrderGuard h
  rcases hs with ⟨hdr, htopo, hin, hsrc, hnread, hedge, hconv⟩
  have hconverted := CoreMemDesign.oblConverted_noUnsupported hconv
  have hcomb := CoreMemDesign.oblComb_of_noComb (CoreMemDesign.seqOblIM_noComb h) hconverted
  simp [CoreMemDesign.seqOblIMC, hcomb, hdr, htopo, hin, hsrc, hnread, hedge, hconv, hguard]

theorem CoreMemDesign.hasComb_eq_false_of_noComb {E : CoreMemDesign}
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body) :
    E.hasComb = false := by
  simp only [CoreMemDesign.hasComb, List.any_eq_false]
  intro p hp
  specialize hno p hp
  cases p <;> simp_all

theorem CoreMemDesign.seqOblIC_to_seqOblI_of_noComb {E : CoreMemDesign}
    (h : E.seqOblIC = true)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body) :
    E.seqOblI = true := by
  have hs := CoreMemDesign.seqOblIC_spec h
  have hguard := CoreMemDesign.seqOblIC_regionOrderGuard h
  have hhas := CoreMemDesign.hasComb_eq_false_of_noComb hno
  simp [CoreMemDesign.seqOblI, hhas, hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hguard]

theorem CoreMemDesign.seqOblIMC_to_seqOblIM_of_noComb {E : CoreMemDesign}
    (h : E.seqOblIMC = true)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body) :
    E.seqOblIM = true := by
  have hs := CoreMemDesign.seqOblIMC_spec h
  have hguard := CoreMemDesign.seqOblIMC_regionOrderGuard h
  have hhas := CoreMemDesign.hasComb_eq_false_of_noComb hno
  simp [CoreMemDesign.seqOblIM, hhas, hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2, hguard]

theorem CoreMemDesign.SeqProfileI.combProcOkI_of_mem {E : CoreMemDesign}
    (hP : E.SeqProfileI) {body : PStmt} (hp : .comb body ∈ E.processes.toList) :
    E.CombProcOkI body := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  rw [Array.getElem?_toList] at hi
  exact hP.procs i (.comb body) hi

theorem CoreMemDesign.SeqProfileI.combAdmission_of_seqOblIC {E : CoreMemDesign}
    (hP : E.SeqProfileI) (hO : E.seqOblIC = true) {body : PStmt}
    (hp : .comb body ∈ E.processes.toList) :
    E.CombProcOkI body ∧ E.combProcOkIB body = true := by
  refine ⟨hP.combProcOkI_of_mem hp, ?_⟩
  obtain ⟨_, hcomb, _, _, _, _, _, _⟩ := CoreMemDesign.seqOblIC_spec hO
  exact (CoreMemDesign.oblComb_spec hcomb (.comb body) hp)

/-- **The obligations of the single-clock profile**: the instant obligations, and for the one clock `clk`: no process
drives it or reads it, an asynchronous reset is an input other than it, it is an input port. -/
def CoreMemDesign.seqOblB (E : CoreMemDesign) (clk : String) : Bool :=
  E.seqOblI && E.oblNoInputWrite clk && E.oblNoClockRead clk && E.oblReset clk && E.oblClockInput clk

/-- The single-clock obligations include the instant obligations. -/
theorem CoreMemDesign.seqOblB_I {E : CoreMemDesign} {clk : String} (h : E.seqOblB clk = true) : E.seqOblI = true := by
  simp only [CoreMemDesign.seqOblB, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- The single-clock obligations, one by one. -/
theorem CoreMemDesign.seqOblB_spec {E : CoreMemDesign} {clk : String} (h : E.seqOblB clk = true) :
    E.seqOblI = true ∧ E.oblNoInputWrite clk = true ∧ E.oblNoClockRead clk = true ∧ E.oblReset clk = true ∧
      E.oblClockInput clk = true := by
  simp only [CoreMemDesign.seqOblB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem CoreMemDesign.seqOblB_noComb {E : CoreMemDesign} {clk : String}
    (h : E.seqOblB clk = true) : E.hasComb = false := by
  exact CoreMemDesign.seqOblI_noComb (CoreMemDesign.seqOblB_spec h).1

/-- **The structure of a clocked family member**, single clock: it instantiates, in the single-clock profile at `clk`,
with its obligations. -/
def SeqDesign (r : Res CoreMemDesign) (clk : String) : Prop :=
  ∃ E, r = .ok E ∧ E.SeqProfile clk ∧ E.seqOblB clk = true

/-- **The structure of a clocked family member, any number of events** (the instant view's): it instantiates, in the
instant profile, with the instant obligations. -/
def SeqDesignI (r : Res CoreMemDesign) : Prop :=
  ∃ E, r = .ok E ∧ E.SeqProfileI ∧ E.seqOblI = true

/-! Public structure predicates for the comb-aware obligation layer.  They are
additive: existing `SeqDesign`/`SeqDesignI` users keep the conservative route,
while future slot/run theorems can target these predicates explicitly. -/
def SeqDesignIC (r : Res CoreMemDesign) : Prop :=
  ∃ E, r = .ok E ∧ E.SeqProfileI ∧ E.seqOblIC = true

def SeqDesignIM (r : Res CoreMemDesign) : Prop :=
  ∃ E, r = .ok E ∧ E.SeqProfileI ∧ E.seqOblIM = true

def SeqDesignIMC (r : Res CoreMemDesign) : Prop :=
  ∃ E, r = .ok E ∧ E.SeqProfileI ∧ E.seqOblIMC = true

/-- A single-clock structure is an instant structure. -/
theorem SeqDesign.toI {r : Res CoreMemDesign} {clk : String} (h : SeqDesign r clk) : SeqDesignI r := by
  obtain ⟨E, hr, hP, hO⟩ := h
  exact ⟨E, hr, hP.toSeqProfileI, CoreMemDesign.seqOblB_I hO⟩

theorem SeqDesign.toIC {r : Res CoreMemDesign} {clk : String} (h : SeqDesign r clk) : SeqDesignIC r := by
  obtain ⟨E, hr, hP, hO⟩ := h
  exact ⟨E, hr, hP.toSeqProfileI, CoreMemDesign.seqOblI_to_seqOblIC (CoreMemDesign.seqOblB_I hO)⟩

theorem SeqDesignI.toIC {r : Res CoreMemDesign} (h : SeqDesignI r) : SeqDesignIC r := by
  obtain ⟨E, hr, hP, hO⟩ := h
  exact ⟨E, hr, hP, CoreMemDesign.seqOblI_to_seqOblIC hO⟩

theorem SeqDesignIM.toIMC {r : Res CoreMemDesign} (h : SeqDesignIM r) : SeqDesignIMC r := by
  obtain ⟨E, hr, hP, hO⟩ := h
  exact ⟨E, hr, hP, CoreMemDesign.seqOblIM_to_seqOblIMC hO⟩

/-- An input port's name is an input name. -/
theorem CoreMemDesign.inputNamesL_of_ports {E : CoreMemDesign} {s : String} {w : Nat}
    (h : (s, w) ∈ E.inputPorts) : s ∈ E.inputNamesL := by
  simp only [CoreMemDesign.inputPorts, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨dc, hdc, hin, rfl, -⟩ := h
  simp only [CoreMemDesign.inputNamesL, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨dc, hdc, hin, rfl⟩

/-- Under the obligations an event source is a one-bit input port. -/
theorem CoreMemDesign.source_port {E : CoreMemDesign} (hO : E.seqOblI = true) {s : String} (hs : s ∈ E.sources) :
    (s, 1) ∈ E.inputPorts := by
  have h := (CoreMemDesign.seqOblI_spec hO).2.2.2.1
  simp only [CoreMemDesign.oblSources, List.all_eq_true, List.contains_iff_mem] at h
  exact h s hs

/-- Under the obligations no process drives an event source. -/
theorem CoreMemDesign.source_undriven {E : CoreMemDesign} (hO : E.seqOblI = true) {s : String}
    (hs : s ∈ E.sources) : s ∉ E.driven := by
  intro hd
  have h := (CoreMemDesign.seqOblI_spec hO).2.2.1
  simp only [CoreMemDesign.oblInputsUndriven, List.all_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq] at h
  exact h s hd s (CoreMemDesign.inputNamesL_of_ports (CoreMemDesign.source_port hO hs)) rfl

theorem CoreMemDesign.source_port_seqOblIC {E : CoreMemDesign} (hO : E.seqOblIC = true)
    {s : String} (hs : s ∈ E.sources) : (s, 1) ∈ E.inputPorts := by
  have h := (CoreMemDesign.seqOblIC_spec hO).2.2.2.2.1
  simp only [CoreMemDesign.oblSources, List.all_eq_true, List.contains_iff_mem] at h
  exact h s hs

theorem CoreMemDesign.source_undriven_seqOblIC {E : CoreMemDesign} (hO : E.seqOblIC = true)
    {s : String} (hs : s ∈ E.sources) : s ∉ E.driven := by
  intro hd
  have h := (CoreMemDesign.seqOblIC_spec hO).2.2.2.1
  simp only [CoreMemDesign.oblInputsUndriven, List.all_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq] at h
  exact h s hd s (CoreMemDesign.inputNamesL_of_ports (CoreMemDesign.source_port_seqOblIC hO hs)) rfl

/-- An edge process's clock and reset are event sources. -/
theorem CoreMemDesign.clock_mem_sources {E : CoreMemDesign} {f : CoreMemEdge}
    (hf : f ∈ E.edgeProcs) : f.clock ∈ E.sources := by
  simp only [CoreMemDesign.sources, List.mem_map]
  exact ⟨f.clockEvent, CoreMemDesign.mem_events.mpr ⟨f, hf, by simp [CoreMemEdge.events]⟩, rfl⟩

theorem CoreMemDesign.reset_mem_sources {E : CoreMemDesign} {f : CoreMemEdge}
    (hf : f ∈ E.edgeProcs) {r : String} (hr : f.reset = some r) : r ∈ E.sources := by
  simp only [CoreMemDesign.sources, List.mem_map]
  refine ⟨⟨r, if f.resetHigh then .posedge else .negedge⟩, CoreMemDesign.mem_events.mpr ⟨f, hf, ?_⟩, rfl⟩
  simp [CoreMemEdge.events, CoreMemEdge.resetEvent?, hr]


/-! ## What the obligations buy: the settle is a fixpoint (§4.5, §10.3; U1 excluded)

The route closes a slot after a fixed number of source-order passes over the continuous assigns. Under the topological
obligation (`topoC`: each assign reads, in what the route evaluates, no target of itself or of a later assign) one pass
already reaches the fixpoint: a further pass changes nothing (`settleV_idem`), so no continuous assignment is out of
date when the slot closes, and the route's settled value is the LRM's. -/

/-- One settle pass changes only the targets of the assigns it runs. -/
theorem CoreMemDesign.settleRaw_frame {E : CoreMemDesign} {mv : MemV} :
    ∀ (procs : List CoreMemProc) (idx : Nat) (r r' : SvState), E.settleRaw mv r idx procs = .ok r' →
      ∀ x, x ∉ assignTargets procs → SvState.lookup r' x = SvState.lookup r x
  | [], _, r, r', h, x, _ => by
      simp only [CoreMemDesign.settleRaw, Res.ok.injEq] at h
      subst h; rfl
  | p :: rest, idx, r, r', h, x, hx => by
      cases p with
      | assign t v =>
          cases t with
          | ident n =>
              have hxn : n ≠ x := fun h' => hx (by subst h'; simp [assignTargets])
              have hxr : x ∉ assignTargets rest := fun h' => hx (by simp [assignTargets] at h' ⊢; exact Or.inr h')
              simp only [CoreMemDesign.settleRaw] at h
              split at h
              · split at h
                · simp only [Res.bind_eq_ok] at h
                  obtain ⟨y, -, h⟩ := h
                  rw [CoreMemDesign.settleRaw_frame rest (idx + 1) _ r' h x hxr, lookup_set']
                  simp [hxn]
                · simp at h
              · split at h
                · simp only [Res.bind_eq_ok] at h
                  obtain ⟨y, -, h⟩ := h
                  rw [CoreMemDesign.settleRaw_frame rest (idx + 1) _ r' h x hxr, lookup_set']
                  simp [hxn]
                · simp at h
          | _ => simp [CoreMemDesign.settleRaw] at h
      | edge f =>
          simp only [CoreMemDesign.settleRaw] at h
          exact CoreMemDesign.settleRaw_frame rest (idx + 1) r r' h x (by simpa [assignTargets] using hx)
      | primitive _ _ _ => simp [CoreMemDesign.settleRaw] at h
      | initial _ => simp [CoreMemDesign.settleRaw] at h
      | comb _ =>
          simp only [CoreMemDesign.settleRaw] at h
          exact CoreMemDesign.settleRaw_frame rest (idx + 1) r r' h x
            (by simpa [assignTargets] using hx)
      | implicit _ => simp [CoreMemDesign.settleRaw] at h
      | latch _ => simp [CoreMemDesign.settleRaw] at h
      | event _ _ =>
          simp only [CoreMemDesign.settleRaw] at h
          exact CoreMemDesign.settleRaw_frame rest (idx + 1) r r' h x (by simpa [assignTargets] using hx)
      | unsupported _ _ => simp [CoreMemDesign.settleRaw] at h

/-- The materialization reads a raw view only through its lookups. -/
theorem CoreMemDesign.matV_congr {E : CoreMemDesign} {r r' : SvState}
    (h : ∀ x, SvState.lookup r x = SvState.lookup r' x) : E.matV r = E.matV r' := by
  unfold CoreMemDesign.matV
  exact List.map_congr_left fun dc _ => by rw [h dc.name]

/-- The materialization at one name reads the raw view only at that name. -/
theorem CoreMemDesign.lookup_matV_congr {E : CoreMemDesign} {r r' : SvState} {x : String}
    (h : SvState.lookup r x = SvState.lookup r' x) :
    SvState.lookup (E.matV r) x = SvState.lookup (E.matV r') x := by
  unfold CoreMemDesign.matV
  induction E.scalar.decls.toList with
  | nil => rfl
  | cons dc ds ih =>
      simp only [List.map_cons, SvState.lookup]
      by_cases hx : dc.name = x
      · subst hx; simp [h]
      · have hx' : (dc.name == x) = false := by simpa using hx
        simp only [hx', Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- **Two passes from views that agree off the remaining targets agree everywhere at the end**, when the assigns are
in topological order: each assign reads only names that are not remaining targets. -/
theorem CoreMemDesign.settleRaw_agree {E : CoreMemDesign} {mv : MemV} :
    ∀ (procs : List CoreMemProc) (idx : Nat) (r1 r2 r1' : SvState), E.topoFrom idx procs = true →
      (∀ x, x ∉ assignTargets procs → SvState.lookup r1 x = SvState.lookup r2 x) →
      E.settleRaw mv r1 idx procs = .ok r1' →
      ∃ r2', E.settleRaw mv r2 idx procs = .ok r2' ∧ ∀ x, SvState.lookup r1' x = SvState.lookup r2' x
  | [], _, r1, r2, r1', _, hag, h => by
      simp only [CoreMemDesign.settleRaw, Res.ok.injEq] at h
      subst h
      exact ⟨r2, rfl, fun x => hag x (by simp [assignTargets])⟩
  | p :: rest, idx, r1, r2, r1', ht, hag, h => by
      simp only [CoreMemDesign.topoFrom, Bool.and_eq_true] at ht
      cases p with
      | assign t v =>
          cases t with
          | ident n =>
              -- the continuation after the assign sets `n` to the same value on both sides
              have hcont : ∀ y, E.settleRaw mv (SvState.set r1 n y) (idx + 1) rest = .ok r1' →
                  ∃ r2', E.settleRaw mv (SvState.set r2 n y) (idx + 1) rest = .ok r2' ∧
                    ∀ x, SvState.lookup r1' x = SvState.lookup r2' x := by
                intro y hy
                have hag' : ∀ x, x ∉ assignTargets rest →
                    SvState.lookup (SvState.set r1 n y) x = SvState.lookup (SvState.set r2 n y) x := by
                  intro x hx
                  rw [lookup_set', lookup_set']
                  by_cases hnx : n = x
                  · simp [hnx]
                  · simp only [hnx, ↓reduceIte]
                    exact hag x (by simp [assignTargets] at hx ⊢; exact ⟨fun h' => hnx h'.symm, hx⟩)
                exact CoreMemDesign.settleRaw_agree rest (idx + 1) _ _ r1' ht.2 hag' hy
              have hnot : ∀ (ns : List String), (ns.all fun x => !(assignTargets (.assign (.ident n) v :: rest)).contains x) = true →
                  ∀ x ∈ ns, SvState.lookup r1 x = SvState.lookup r2 x := by
                intro ns hns x hx
                simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
                  beq_iff_eq] at hns
                exact hag x fun hxt => hns x hx x hxt rfl
              simp only [CoreMemDesign.settleRaw] at h
              have ht1 := ht.1
              split at h
              · rename_i hm
                simp only [hm, ↓reduceIte] at ht1
                cases hw : E.scalarWidth? n with
                | none => simp [hw] at h
                | some w =>
                    simp only [hw, Res.bind_eq_ok] at h ht1
                    obtain ⟨y, hy, h⟩ := h
                    have hreads := hnot _ ht1
                    have hy2 : E.evalV E.env E.elems (E.matV r2) mv (some w) v = .ok y := by
                      rw [← CoreMemDesign.evalV_congr (some w) v
                        (fun x hx => CoreMemDesign.lookup_matV_congr (hreads x hx))]
                      exact hy
                    obtain ⟨r2', h2, hfin⟩ := hcont y h
                    exact ⟨r2', by simp [CoreMemDesign.settleRaw, hm, hw, hy2, h2], hfin⟩
              · rename_i hm
                simp only [hm, Bool.false_eq_true, ↓reduceIte] at ht1
                cases hc : E.compiledAssigns[idx]? with
                | none => simp [hc] at h
                | some oc =>
                    cases oc with
                    | none => simp [hc] at h
                    | some c =>
                        simp only [hc, Res.bind_eq_ok] at h ht1
                        obtain ⟨y, hy, h⟩ := h
                        have hy2 : evalPure2 r2 c = .ok y := by rw [← evalPure2_congr (hnot _ ht1)]; exact hy
                        obtain ⟨r2', h2, hfin⟩ := hcont y h
                        exact ⟨r2', by simp [CoreMemDesign.settleRaw, hm, hc, hy2, h2], hfin⟩
          | _ => simp [CoreMemDesign.settleRaw] at h
      | edge f =>
          simp only [CoreMemDesign.settleRaw] at h
          obtain ⟨r2', h2, hfin⟩ := CoreMemDesign.settleRaw_agree rest (idx + 1) r1 r2 r1' ht.2
            (fun x hx => hag x (by simpa [assignTargets] using hx)) h
          exact ⟨r2', by simp [CoreMemDesign.settleRaw, h2], hfin⟩
      | primitive _ _ _ => simp [CoreMemDesign.settleRaw] at h
      | initial _ => simp [CoreMemDesign.settleRaw] at h
      | comb _ =>
          simp only [CoreMemDesign.settleRaw] at h
          obtain ⟨r2', h2, hfin⟩ := CoreMemDesign.settleRaw_agree rest (idx + 1) r1 r2 r1' ht.2
            (fun x hx => hag x (by simpa [assignTargets] using hx)) h
          exact ⟨r2', by simp [CoreMemDesign.settleRaw, h2], hfin⟩
      | implicit _ => simp [CoreMemDesign.settleRaw] at h
      | latch _ => simp [CoreMemDesign.settleRaw] at h
      | event _ _ =>
          simp only [CoreMemDesign.settleRaw] at h
          obtain ⟨r2', h2, hfin⟩ := CoreMemDesign.settleRaw_agree rest (idx + 1) r1 r2 r1' ht.2
            (fun x hx => hag x (by simpa [assignTargets] using hx)) h
          exact ⟨r2', by simp [CoreMemDesign.settleRaw, h2], hfin⟩
      | unsupported _ _ => simp [CoreMemDesign.settleRaw] at h

/-- **THE SETTLE IS A FIXPOINT**: under the topological obligation, from a materialized view (every view of a coherent
state is one, `matV_view`), one more settle pass after a settle pass changes nothing, whatever the memory view. So the
route's slot never closes with a continuous assignment out of date (§4.5, §10.3: the condition U1 violates), and its
extra passes are idle. -/
theorem CoreMemDesign.settleV_idem {E : CoreMemDesign} (ht : E.topoC = true) {mv : MemV} {v v' : SvState}
    (hv : E.matV v = v) (h : E.settleV mv v = .ok v') : E.settleV mv v' = .ok v' := by
  simp only [CoreMemDesign.settleV, Res.bind_eq_ok, Res.ok.injEq] at h
  obtain ⟨r1, hr1, rfl⟩ := h
  have hinv : ∀ x, x ∉ assignTargets E.processes.toList → SvState.lookup v x = SvState.lookup (E.matV r1) x := by
    intro x hx
    have hf := CoreMemDesign.settleRaw_frame _ _ _ _ hr1 x hx
    calc SvState.lookup v x = SvState.lookup (E.matV v) x := by rw [hv]
      _ = SvState.lookup (E.matV r1) x := CoreMemDesign.lookup_matV_congr hf.symm
  obtain ⟨r2, hr2, hagree⟩ := CoreMemDesign.settleRaw_agree E.processes.toList 0 v (E.matV r1) r1 ht hinv hr1
  simp only [CoreMemDesign.settleV, hr2, Res.ok_bind, Res.ok.injEq]
  exact (CoreMemDesign.matV_congr hagree).symm

#print axioms CoreMemDesign.settleV_idem

/-- **The slot under the obligations**: one settle pass before the edge, one after (`slotV`'s second passes are idle). -/
def CoreMemDesign.slot1V (E : CoreMemDesign) (v : SvState) (mv : MemV) (entry : SvState) : Res (SvState × MemV) := do
  let p ← E.settleV mv (applyInputs2 E.scalar.toDesign2 entry v)
  let r ← E.edgesV v p p mv E.processes.toList
  let s ← E.settleV (commitMemV mv r.2.2) (commitNba2 r.1 r.2.1)
  .ok (s, commitMemV mv r.2.2)

/-- **The cycle under the obligations**, two `slot1V`s. -/
def CoreMemDesign.cycle1V (E : CoreMemDesign) (clk : String) (σ : SvState × MemV) (data : SvState) :
    Res ((SvState × MemV) × (SvState × MemV)) := do
  let pre ← E.slot1V σ.1 σ.2 (lowEntry clk data)
  let post ← E.slot1V pre.1 pre.2 (highEntry clk)
  .ok (pre, post)

/-- A settle pass's result is materialized (on distinct 4-state declarations). -/
theorem CoreMemDesign.matV_settleV {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) {mv : MemV} {v v' : SvState} (h : E.settleV mv v = .ok v') : E.matV v' = v' := by
  simp only [CoreMemDesign.settleV, Res.bind_eq_ok, Res.ok.injEq] at h
  obtain ⟨r, -, rfl⟩ := h
  rw [← E.view_storeFromView r]
  exact CoreMemDesign.matV_view hnd h4 (E.typed_storeFromView r)

theorem CoreMemDesign.runCombSettleQuiesceV_of_noComb_result
    {E : CoreMemDesign} {n : Nat} {mv : MemV} {before current settled : SvState}
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hbefore : E.matV before = before) (hcurrent : E.matV current = current)
    (hsettle : E.settleV mv current = .ok settled)
    (hsettled : E.settleV mv settled = .ok settled)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text) :
    E.runCombSettleQuiesceV (n + 2) mv before current E.processes.toList = .ok settled := by
  have hmat : E.matV settled = settled := E.matV_settleV hnd h4 hsettle
  induction n generalizing before current with
  | zero =>
      simp only [CoreMemDesign.runCombSettleQuiesceV,
        E.runCombV_of_noComb hnd h4 hbefore hcurrent hno hconverted, Res.ok_bind]
      rw [hcurrent, hsettle]
      by_cases heq : current = settled
      · have hEq : (current == settled) = true := beq_iff_eq.mpr heq
        simp only [Res.ok_bind, Res.pure_eq, hEq, ↓reduceIte]
      · have hNe : (current == settled) = false := beq_eq_false_iff_ne.mpr heq
        simp only [Res.ok_bind, Res.pure_eq, hNe, Bool.false_eq_true, ↓reduceIte]
        change E.runCombSettleQuiesceV 1 mv current settled E.processes.toList = .ok settled
        exact E.runCombSettleQuiesceV_of_noComb hnd h4 hcurrent hmat hsettled hno hconverted
  | succ n ih =>
      simp only [CoreMemDesign.runCombSettleQuiesceV,
        E.runCombV_of_noComb hnd h4 hbefore hcurrent hno hconverted, Res.ok_bind]
      rw [hcurrent, hsettle]
      by_cases heq : current = settled
      · have hEq : (current == settled) = true := beq_iff_eq.mpr heq
        simp only [Res.ok_bind, Res.pure_eq, hEq, ↓reduceIte]
      · have hNe : (current == settled) = false := beq_eq_false_iff_ne.mpr heq
        simp only [Res.ok_bind, Res.pure_eq, hNe, Bool.false_eq_true, ↓reduceIte]
        change E.runCombSettleQuiesceV (n + 2) mv current settled E.processes.toList = .ok settled
        exact ih (before := current) (current := settled) hcurrent hmat hsettled

/-- The view a slot commits its edge updates on is materialized (it is the view of a typed store). -/
theorem CoreMemDesign.matV_commit_of_slot {E : CoreMemDesign} (hP : E.SeqProfileI)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory) {entry : SvState}
    (hty : EntryTyped E.scalar.toDesign2 entry) {p : SvState}
    (hp : E.settleV (E.memOf st.memory) (applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar)) = .ok p)
    {r : ExecV} (hr : E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) E.processes.toList = .ok r) :
    E.matV (commitNba2 r.1 r.2.1) = commitNba2 r.1 r.2.1 := by
  have hmi : E.applyMemoryInputs entry st.memory = st.memory := E.applyMemoryInputs_id hP.mems entry st.memory
  have hTin : E.scalar.Typed (E.scalar.applyInputs st.scalar entry) := hc.typed.applyInputs entry
  have hci := E.normalizeScalar_coherent { st with memory := E.applyMemoryInputs entry st.memory } hTin
  have hvi : E.scalar.view (E.normalizeScalar { st with memory := E.applyMemoryInputs entry st.memory }
      (E.scalar.applyInputs st.scalar entry)).scalar =
        applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) := by
    rw [E.normalizeScalar_view, Elab.view_applyInputs hP.names hP.four hc.typed hty]
  have hmemi : (E.normalizeScalar { st with memory := E.applyMemoryInputs entry st.memory }
      (E.scalar.applyInputs st.scalar entry)).memory = st.memory := hmi
  obtain ⟨st0, -, hv0, hc0, hm0⟩ := CoreMemDesign.settleAssign_seq hP hci (by rw [hmemi]; exact hmc)
    (by rw [hvi, hmemi]; exact hp)
  rw [hmemi] at hm0
  rcases r with ⟨r1, r2, r3⟩
  obtain ⟨st2, -, hv2, hc2, -⟩ := CoreMemDesign.runEdges_V hP.names hP.four
    (E.scalar.view st.scalar) p E.processes.toList hP.shapes st0 r1 r2 r3 hc0 (by rw [hm0]; exact hmc)
    (by rw [hv0, hm0]; exact hr)
  have hT2 : E.scalarEdge.base.Typed st2.scalar := by rw [hP.base]; exact hc2.typed
  have hTc : E.scalar.Typed (E.scalarEdge.commit st2.scalar r2) := by
    have := Elab1.typed_commit (E := E.scalarEdge) r2 hT2
    rwa [hP.base] at this
  have hvc : E.scalar.view (E.scalarEdge.commit st2.scalar r2) = commitNba2 r1 r2 := by
    have := Elab1.view_commit (E := E.scalarEdge) (by rw [hP.base]; exact hP.four) r2 hT2
    rw [hP.base] at this
    rw [this, hv2]
  show E.matV (commitNba2 r1 r2) = commitNba2 r1 r2
  rw [← hvc]
  exact CoreMemDesign.matV_view hP.names hP.four hTc

theorem CoreMemDesign.slotCombV_eq_slotV_of_noComb {E : CoreMemDesign}
    (hP : E.SeqProfileI) (ht : E.topoC = true)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hconverted : ∀ p ∈ E.processes.toList, ∀ kind text, p ≠ .unsupported kind text) :
    E.slotCombV (E.scalar.view st.scalar) (E.memOf st.memory) entry =
      E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry := by
  have hview : E.matV (E.scalar.view st.scalar) = E.scalar.view st.scalar :=
    CoreMemDesign.matV_view hP.names hP.four hc.typed
  have hin : E.matV (applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar)) =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) := by
    rw [← Elab.view_applyInputs hP.names hP.four hc.typed hty]
    exact CoreMemDesign.matV_view hP.names hP.four (hc.typed.applyInputs entry)
  simp only [CoreMemDesign.slotCombV, CoreMemDesign.slotV]
  cases hp : E.settleV (E.memOf st.memory)
      (applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar)) with
  | timeout => rfl
  | unsupported msg => rfl
  | ok p0 =>
      have hpfix : E.settleV (E.memOf st.memory) p0 = .ok p0 :=
        CoreMemDesign.settleV_idem ht hin hp
      have hmatp0 : E.matV p0 = p0 := CoreMemDesign.matV_settleV hP.names hP.four hp
      have hpre := CoreMemDesign.runCombSettleQuiesceV_of_noComb_result
        (n := 4094) hP.names hP.four hview hmatp0 hpfix hpfix hno hconverted
      have hpre' : E.runCombSettleQuiesceV 4096 (E.memOf st.memory)
          (E.scalar.view st.scalar) p0 E.processes.toList = .ok p0 := by
        simpa using hpre
      simp only [hp, Res.ok_bind, Res.pure_eq]
      rw [hpre', hpfix]
      cases hr : E.edgesV (E.scalar.view st.scalar) p0 p0 (E.memOf st.memory) E.processes.toList with
      | timeout => simp only [hpfix, hr, Res.ok_bind, Res.pure_eq, Res.timeout_bind]
      | unsupported msg => simp only [hpfix, hr, Res.ok_bind, Res.pure_eq, Res.unsupported_bind]
      | ok r =>
          cases hs : E.settleV (commitMemV (E.memOf st.memory) r.2.2)
              (commitNba2 r.1 r.2.1) with
          | timeout => simp only [hpfix, hr, hs, Res.ok_bind, Res.pure_eq, Res.timeout_bind]
          | unsupported msg => simp only [hpfix, hr, hs, Res.ok_bind, Res.pure_eq, Res.unsupported_bind]
          | ok s1 =>
              have hmatc := CoreMemDesign.matV_commit_of_slot hP hc hmc hty hp hr
              have hsfix := CoreMemDesign.settleV_idem ht hmatc hs
              have hmats1 := CoreMemDesign.matV_settleV hP.names hP.four hs
              have hpost := CoreMemDesign.runCombSettleQuiesceV_of_noComb_result
                (n := 4094) hP.names hP.four hmatp0 hmats1 hsfix hsfix hno hconverted
              have hpost' : E.runCombSettleQuiesceV 4096
                  (commitMemV (E.memOf st.memory) r.2.2) p0 s1 E.processes.toList = .ok s1 := by
                simpa using hpost
              simp only [hpfix, hr, hs, Res.ok_bind, Res.pure_eq]
              rw [hpost', hsfix]


/-- **THE SLOT UNDER THE OBLIGATIONS**: from a coherent state's view and memory view and a typed entry, the route's slot
(four settle passes) and the one-pass slot agree. -/
theorem CoreMemDesign.slotV_eq_slot1V {E : CoreMemDesign} (hP : E.SeqProfileI)
    (ht : E.topoC = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory) {entry : SvState}
    (hty : EntryTyped E.scalar.toDesign2 entry) :
    E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry =
      E.slot1V (E.scalar.view st.scalar) (E.memOf st.memory) entry := by
  have hin : E.matV (applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar)) =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) := by
    rw [← Elab.view_applyInputs hP.names hP.four hc.typed hty]
    exact CoreMemDesign.matV_view hP.names hP.four (hc.typed.applyInputs entry)
  simp only [CoreMemDesign.slotV, CoreMemDesign.slot1V]
  cases hp : E.settleV (E.memOf st.memory) (applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar)) with
  | ok p =>
      simp only [Res.ok_bind, CoreMemDesign.settleV_idem ht hin hp]
      cases hr : E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) E.processes.toList with
      | ok r =>
          simp only [Res.ok_bind]
          cases hs : E.settleV (commitMemV (E.memOf st.memory) r.2.2) (commitNba2 r.1 r.2.1) with
          | ok s1 =>
              simp only [Res.ok_bind]
              rw [CoreMemDesign.settleV_idem ht (CoreMemDesign.matV_commit_of_slot hP hc hmc hty hp hr) hs]
              rfl
          | timeout => rfl
          | unsupported m => rfl
      | timeout => rfl
      | unsupported m => rfl
  | timeout => rfl
  | unsupported m => rfl

/-! ## What the obligations buy: the edge order does not matter (rule 4)

The route runs the edge processes of a slot in source order; the LRM leaves the order open. Under `oblEdgeOrder` and
one driver per signal, every order gives the same committed view: with at most one edge process there is nothing to
order (`edgesV_single`); with nonblocking whole-signal bodies each body reads the same view, issues no memory record,
and the queues write disjoint signals, so their commits commute (`edgesV_perm`, through `commitNba2_perm`). -/

mutual

/-- An `nbaWhole` body leaves the view alone, issues updates of the signals it writes, and no memory record. -/
theorem CoreMemDesign.execV_nbaWhole {E : CoreMemDesign} (v : SvState) (mv : MemV) :
    ∀ (b : PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV), b.nbaWhole = true →
      E.execV E.env v mv b = .ok (v', q, mq) → v' = v ∧ (∀ u ∈ q, u.1 ∈ b.writes) ∧ mq = []
  | .nbaAssign t e, v', q, mq, _, h => by
      simp only [CoreMemDesign.execV] at h
      split at h
      · simp at h
      · simp only [Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨x, -, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, by simp [PStmt.writes], rfl⟩
  | .nbaAssignL lhs e, v', q, mq, hb, h => by
      cases lhs with
      | ident t =>
          simp only [CoreMemDesign.execV] at h
          split at h
          · simp at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨x, -, rfl, rfl, rfl⟩ := h
            exact ⟨rfl, by simp [PStmt.writes, PLhs.baseNames], rfl⟩
      | _ => simp [PStmt.nbaWhole] at hb
  | .ifStmt c y n, v', q, mq, hb, h => by
      simp only [PStmt.nbaWhole, Bool.and_eq_true] at hb
      simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
      obtain ⟨cv, -, h⟩ := h
      split at h
      · obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execV_nbaWhole v mv y v' q mq hb.1 h
        exact ⟨h1, fun u hu => by simp only [PStmt.writes, List.mem_append]; exact Or.inl (h2 u hu), h3⟩
      · cases n with
        | none =>
            simp only [CoreMemDesign.execOptV, Res.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨rfl, by simp, rfl⟩
        | some s =>
            simp only [CoreMemDesign.execOptV] at h
            simp only [PStmt.optNbaWhole] at hb
            obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execV_nbaWhole v mv s v' q mq hb.2 h
            exact ⟨h1, fun u hu => by
              simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inr (h2 u hu), h3⟩
  | .block body, v', q, mq, hb, h => by
      simp only [PStmt.nbaWhole] at hb
      simp only [CoreMemDesign.execV] at h
      obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execListV_nbaWhole v mv body v' q mq hb h
      exact ⟨h1, fun u hu => by simp only [PStmt.writes]; exact h2 u hu, h3⟩
  | .caseStmt subject items d mode check, v', q, mq, hb, h => by
      simp only [PStmt.nbaWhole, Bool.and_eq_true] at hb
      have hdflt : ∀ r, E.execOptV E.env v mv d = .ok r → r.1 = v ∧ (∀ u ∈ r.2.1, u.1 ∈ PStmt.optWrites d) ∧ r.2.2 = [] := by
        intro r hr
        cases d with
        | none =>
            simp only [CoreMemDesign.execOptV, Res.ok.injEq] at hr
            subst hr
            exact ⟨rfl, by simp, rfl⟩
        | some s =>
            simp only [CoreMemDesign.execOptV] at hr
            simp only [PStmt.optNbaWhole] at hb
            exact CoreMemDesign.execV_nbaWhole v mv s r.1 r.2.1 r.2.2 hb.2 hr
      have hitems : ∀ sv res, E.execItemsV E.env v mv sv mode items (E.execOptV E.env v mv d) = .ok res →
          res.1 = v ∧ (∀ u ∈ res.2.1, u.1 ∈ (PStmt.caseStmt subject items d mode check).writes) ∧ res.2.2 = [] := by
        intro sv res hres
        obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execItemsV_nbaWhole v mv sv mode items _ res hb.1 hdflt hres
        exact ⟨h1, fun u hu => by simp only [PStmt.writes]; exact h2 u hu, h3⟩
      simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
      obtain ⟨sv, -, h⟩ := h
      cases check
      case none => exact hitems sv (v', q, mq) h
      all_goals
        simp only [Res.bind_eq_ok] at h
        obtain ⟨n, -, h⟩ := h
        split at h
        · exact hitems sv (v', q, mq) h
        · simp at h
  | .blockingAssign _ _, _, _, _, hb, _ => by simp [PStmt.nbaWhole] at hb
  | .blockingAssignL _ _, _, _, _, hb, _ => by simp [PStmt.nbaWhole] at hb
  | .forLoop .., _, _, _, hb, _ => by simp [PStmt.nbaWhole] at hb
  | .unsupported .., _, _, _, hb, _ => by simp [PStmt.nbaWhole] at hb

/-- The list form of `execV_nbaWhole`. -/
theorem CoreMemDesign.execListV_nbaWhole {E : CoreMemDesign} (v : SvState) (mv : MemV) :
    ∀ (bs : List PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV), PStmt.listNbaWhole bs = true →
      E.execListV E.env v mv bs = .ok (v', q, mq) → v' = v ∧ (∀ u ∈ q, u.1 ∈ PStmt.listWrites bs) ∧ mq = []
  | [], v', q, mq, _, h => by
      simp only [CoreMemDesign.execListV, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, by simp, rfl⟩
  | s :: ss, v', q, mq, hb, h => by
      simp only [PStmt.listNbaWhole, Bool.and_eq_true] at hb
      simp only [CoreMemDesign.execListV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨⟨v1, a, ma⟩, h1, ⟨v2, b, mb⟩, h2, hq⟩ := h
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      obtain ⟨hv1, ha, hma⟩ := CoreMemDesign.execV_nbaWhole v mv s v1 a ma hb.1 h1
      rw [hv1] at h2
      obtain ⟨hv2, hb', hmb⟩ := CoreMemDesign.execListV_nbaWhole v mv ss v2 b mb hb.2 h2
      refine ⟨hv2, fun u hu => ?_, by simp [hma, hmb]⟩
      simp only [PStmt.listWrites, List.mem_append]
      rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl (ha u hu)
      · exact Or.inr (hb' u hu)

/-- The arms of a `case` in `nbaWhole` form: the view is left alone, the updates write the arms' or the default's
signals, no memory record. -/
theorem CoreMemDesign.execItemsV_nbaWhole {E : CoreMemDesign} (v : SvState) (mv : MemV) (sv : LVec)
    (mode : CaseMode) :
    ∀ (items : List (List PExpr × PStmt)) (dflt : Res ExecV) (res : ExecV) {D : List String},
      PStmt.itemsNbaWhole items = true →
      (∀ r, dflt = .ok r → r.1 = v ∧ (∀ u ∈ r.2.1, u.1 ∈ D) ∧ r.2.2 = []) →
      E.execItemsV E.env v mv sv mode items dflt = .ok res →
      res.1 = v ∧ (∀ u ∈ res.2.1, u.1 ∈ PStmt.itemsWrites items ++ D) ∧ res.2.2 = []
  | [], dflt, res, D, _, hd, h => by
      simp only [CoreMemDesign.execItemsV] at h
      obtain ⟨h1, h2, h3⟩ := hd res h
      exact ⟨h1, fun u hu => by simp [PStmt.itemsWrites, h2 u hu], h3⟩
  | (ps, b) :: rest, dflt, res, D, hb, hd, h => by
      simp only [PStmt.itemsNbaWhole, Bool.and_eq_true] at hb
      simp only [CoreMemDesign.execItemsV, Res.bind_eq_ok] at h
      obtain ⟨vals, -, h⟩ := h
      split at h
      · obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execV_nbaWhole v mv b res.1 res.2.1 res.2.2 hb.1 h
        exact ⟨h1, fun u hu => by
          simp only [PStmt.itemsWrites, List.mem_append]; exact Or.inl (Or.inl (h2 u hu)), h3⟩
      · obtain ⟨h1, h2, h3⟩ := CoreMemDesign.execItemsV_nbaWhole v mv sv mode rest dflt res hb.2 hd h
        refine ⟨h1, fun u hu => ?_, h3⟩
        have := h2 u hu
        simp only [PStmt.itemsWrites, List.mem_append] at this ⊢
        rcases this with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

end

theorem CoreMemDesign.edgesV_cons_mk_local {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    {p : CoreMemProc} {rest : List CoreMemProc} {q : NbaQueue2} {mq : MemQV} {rr : ExecV}
    (h1 : E.edgesV before after v mv rest = .ok rr)
    (he : p.edge? = none ∧ q = [] ∧ mq = [] ∨
      ∃ f, p.edge? = some f ∧ f.fires before after = true ∧ E.execV E.env v mv f.body = .ok (v, q, mq)) :
    E.edgesV before after v mv (p :: rest) = .ok (rr.1, q ++ rr.2.1, mq ++ rr.2.2) := by
  rcases he with ⟨hnone, rfl, rfl⟩ | ⟨f, hpe, hf, hb⟩
  · rw [CoreMemDesign.edgesV_cons_none hnone]
    simpa using h1
  · rw [CoreMemDesign.edgesV_cons_some hpe]
    simp [hpe, hf, hb, h1]

/-- Two enabled edge processes with scalar or memory NBAs commute over a fixed
continuation.  The evaluator results are supplied at the real `execV` boundary. -/
theorem CoreMemDesign.edgesV_swap_local {E : CoreMemDesign}
    {before after v : SvState} {mv : MemV} {p q : CoreMemProc} {rest : List CoreMemProc}
    {qp qq qr : NbaQueue2} {mp mq mr : MemQV} {rv : SvState}
    (hp : ∃ f, p.edge? = some f ∧ f.fires before after = true ∧ E.execV E.env v mv f.body = .ok (v, qp, mp))
    (hq : ∃ f, q.edge? = some f ∧ f.fires before after = true ∧ E.execV E.env v mv f.body = .ok (v, qq, mq))
    (hr : E.edgesV before after v mv rest = .ok (rv, qr, mr))
    (hdisjS : ∀ u ∈ qp, ∀ u' ∈ qq, u.1 ≠ u'.1)
    (hdisjM : ∀ u ∈ mp, ∀ u' ∈ mq, u.1 ≠ u'.1)
    (hnd : (v.map Prod.fst).Nodup) :
    ∃ r₁ r₂,
      E.edgesV before after v mv (p :: q :: rest) = .ok r₁ ∧
      E.edgesV before after v mv (q :: p :: rest) = .ok r₂ ∧
      r₁.1 = r₂.1 ∧ commitNba2 v r₁.2.1 = commitNba2 v r₂.2.1 ∧
        commitMemV mv r₁.2.2 = commitMemV mv r₂.2.2 := by
  obtain ⟨fp, hp, hfp, hbp⟩ := hp
  obtain ⟨fq, hq, hfq, hbq⟩ := hq
  let r₁ : ExecV := (rv, qp ++ qq ++ qr, mp ++ mq ++ mr)
  let r₂ : ExecV := (rv, qq ++ qp ++ qr, mq ++ mp ++ mr)
  have h₁ : E.edgesV before after v mv (p :: q :: rest) = .ok r₁ := by
    have hqrest := CoreMemDesign.edgesV_cons_mk_local hr
      (Or.inr ⟨fq, hq, hfq, hbq⟩)
    simpa [r₁] using CoreMemDesign.edgesV_cons_mk_local hqrest
      (Or.inr ⟨fp, hp, hfp, hbp⟩)
  have h₂ : E.edgesV before after v mv (q :: p :: rest) = .ok r₂ := by
    have hprest := CoreMemDesign.edgesV_cons_mk_local hr
      (Or.inr ⟨fp, hp, hfp, hbp⟩)
    simpa [r₂] using CoreMemDesign.edgesV_cons_mk_local hprest
      (Or.inr ⟨fq, hq, hfq, hbq⟩)
  refine ⟨r₁, r₂, h₁, h₂, ?_, ?_, ?_⟩
  · rfl
  · simp only [r₁, r₂]
    calc
      commitNba2 v (qp ++ qq ++ qr) = commitNba2 (commitNba2 v (qp ++ qq)) qr := by
        rw [commitNba2_append]
      _ = commitNba2 (commitNba2 v (qq ++ qp)) qr := by
        rw [commitNba2_swap hnd (fun u hu u' hu' => Or.inl (hdisjS u hu u' hu'))]
      _ = commitNba2 v (qq ++ qp ++ qr) := by
        symm
        rw [commitNba2_append]
  · simp only [r₁, r₂]
    calc
      commitMemV mv (mp ++ mq ++ mr) = commitMemV (commitMemV mv (mp ++ mq)) mr := by
        rw [commitMemV_append]
      _ = commitMemV (commitMemV mv (mq ++ mp)) mr := by
        rw [commitMemV_swap hdisjM]
      _ = commitMemV mv (mq ++ mp ++ mr) := by
        symm
        rw [commitMemV_append]

/-! The admission-side write sets provide the queue disjointness needed by the
    local diamond.  The evaluator receipts remain explicit, so this adapter
    does not treat the parser predicate as an executor result. -/
theorem CoreMemDesign.edgesV_swap_of_write_disjoint {E : CoreMemDesign}
    {before after v : SvState} {mv : MemV} {p q : CoreMemProc} {rest : List CoreMemProc}
    {qp qq qr : NbaQueue2} {mp mq mr : MemQV} {rv : SvState}
    (hp : ∃ f, p.edge? = some f ∧ f.fires before after = true ∧
      E.execV E.env v mv f.body = .ok (v, qp, mp) ∧
      (∀ u ∈ qp, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mp, u.1 ∈ f.body.writes))
    (hq : ∃ f, q.edge? = some f ∧ f.fires before after = true ∧
      E.execV E.env v mv f.body = .ok (v, qq, mq) ∧
      (∀ u ∈ qq, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes))
    (hr : E.edgesV before after v mv rest = .ok (rv, qr, mr))
    (hwrite : ∀ x ∈ CoreMemProc.targets p, ∀ y ∈ CoreMemProc.targets q, x ≠ y)
    (hnd : (v.map Prod.fst).Nodup) :
    ∃ r₁ r₂,
      E.edgesV before after v mv (p :: q :: rest) = .ok r₁ ∧
      E.edgesV before after v mv (q :: p :: rest) = .ok r₂ ∧
      r₁.1 = r₂.1 ∧ commitNba2 v r₁.2.1 = commitNba2 v r₂.2.1 ∧
      commitMemV mv r₁.2.2 = commitMemV mv r₂.2.2 := by
  obtain ⟨fp, hpe, hfp, hbp, hqp, hmp⟩ := hp
  obtain ⟨fq, hqe, hfq, hbq, hqq, hmq⟩ := hq
  apply CoreMemDesign.edgesV_swap_local
  · exact ⟨fp, hpe, hfp, hbp⟩
  · exact ⟨fq, hqe, hfq, hbq⟩
  · exact hr
  · intro u hu u' hu' he
    have huP : u.1 ∈ p.targets := by
      rw [CoreMemProc.targets_of_edge? hpe]
      simp only [List.mem_eraseDups]
      exact hqp u hu
    have huQ : u'.1 ∈ q.targets := by
      rw [CoreMemProc.targets_of_edge? hqe]
      simp only [List.mem_eraseDups]
      exact hqq u' hu'
    exact hwrite u.1 huP u'.1 huQ he
  · intro u hu u' hu' he
    have huP : u.1 ∈ p.targets := by
      rw [CoreMemProc.targets_of_edge? hpe]
      simp only [List.mem_eraseDups]
      exact hmp u hu
    have huQ : u'.1 ∈ q.targets := by
      rw [CoreMemProc.targets_of_edge? hqe]
      simp only [List.mem_eraseDups]
      exact hmq u' hu'
    exact hwrite u.1 huP u'.1 huQ he
  · exact hnd

/-- A direct memory-element NBA leaves scalar state and scalar queue unchanged. -/
theorem CoreMemDesign.execV_memory_leaf {E : CoreMemDesign} {v : SvState} {mv : MemV}
    {name : String} {index : PExpr} {e : PExpr} {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (env : IEnv) (hmd : ∃ md, E.memDecl? name = some md)
    (h : E.execV env v mv (.nbaAssignL (.arrayElem name [index]) e) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 = name) := by
  simp only [CoreMemDesign.execV] at h
  obtain ⟨md, hd⟩ := hmd
  cases hx : E.memDecl? name with
  | none => simp [hx] at hd
  | some md' =>
      have heq : md = md' := Option.some.inj (hd.symm.trans hx)
      subst md'
      simp only [hx, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨x, -, iv, -, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, rfl, ?_⟩
      have hsource := (CoreMemDesign.memDecl?_some hx).2
      simp only [CoreMemDecl.issueV, memIss]
      generalize hs : PExpr.indexSigned env index = sg
      cases hk : md.shape.index? sg iv
      · simp [hs, hk]
      · simp [hs, hk, hsource]

/-! The leaf receipt in the parser's write-set shape.  This is the adapter used
    by the edge diamond, while `execV_memory_leaf` above keeps the stronger
    exact target-name fact. -/
theorem CoreMemDesign.execV_memory_leaf_write_set {E : CoreMemDesign} {v : SvState} {mv : MemV}
    {name : String} {index : PExpr} {e : PExpr} {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (env : IEnv) (hmd : ∃ md, E.memDecl? name = some md)
    (h : E.execV env v mv (PStmt.nbaAssignL (.arrayElem name [index]) e) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧
      (∀ u ∈ mq, u.1 ∈ (PStmt.nbaAssignL (.arrayElem name [index]) e).writes) := by
  obtain ⟨hv, hq, hm⟩ := CoreMemDesign.execV_memory_leaf env hmd h
  refine ⟨hv, hq, ?_⟩
  intro u hu
  simpa [PStmt.writes, PLhs.baseNames] using hm u hu

/-! A first recursive receipt rung for a source-shaped block of memory leaves.
    The premise names the exact leaf constructors and resolves every target
    through the design's memory declarations. -/
theorem CoreMemDesign.execListV_memory_leaves {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (bs : List PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      (∀ s ∈ bs, ∃ name index e, s = .nbaAssignL (.arrayElem name [index]) e ∧
        ∃ md, E.memDecl? name = some md) →
      E.execListV env v mv bs = .ok (v', q, mq) →
      v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ PStmt.listWrites bs)
  | [], v', q, mq, hs, h => by
      simp only [CoreMemDesign.execListV, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp⟩
  | s :: ss, v', q, mq, hs, h => by
      obtain ⟨name, index, e, rfl, hmd⟩ := hs s (by simp)
      have hss : ∀ t ∈ ss, ∃ name index e, t = .nbaAssignL (.arrayElem name [index]) e ∧
          ∃ md, E.memDecl? name = some md := by
        intro t ht
        exact hs t (by simp [ht])
      simp only [CoreMemDesign.execListV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨⟨v1, a, ma⟩, h1, ⟨v2, b, mb⟩, h2, hq⟩ := h
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      obtain ⟨hv1, ha, hma⟩ := CoreMemDesign.execV_memory_leaf_write_set env hmd h1
      rw [hv1] at h2
      obtain ⟨hv2, hb, hmb⟩ := CoreMemDesign.execListV_memory_leaves env v mv ss v2 b mb hss h2
      refine ⟨hv2, by simp [ha, hb], ?_⟩
      intro u hu
      simp only [PStmt.listWrites, List.mem_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (hma u hu)
      · exact Or.inr (hmb u hu)

/-! A deliberately small parser-native body profile for the next receipt rung.
    It admits memory leaves under conditionals and blocks, while leaving case
    arms and loops to their own receipts. -/
mutual
def _root_.LeanModels.Sv.PStmt.memoryLeafB : PStmt → Bool
  | .nbaAssignL (.arrayElem _ [_]) _ => true
  | .ifStmt _ y n => PStmt.memoryLeafB y && PStmt.optMemoryLeafB n
  | .block body => PStmt.listMemoryLeafB body
  | _ => false
termination_by structural s => s

def _root_.LeanModels.Sv.PStmt.optMemoryLeafB : Option PStmt → Bool
  | none => true
  | some s => PStmt.memoryLeafB s
termination_by structural o => o

def _root_.LeanModels.Sv.PStmt.listMemoryLeafB : List PStmt → Bool
  | [] => true
  | s :: ss => PStmt.memoryLeafB s && PStmt.listMemoryLeafB ss
termination_by structural xs => xs
end

mutual
theorem CoreMemDesign.execV_memoryLeafBody {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (b : PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      b.memoryLeafB = true →
      (∀ n ∈ b.writes, ∃ md, E.memDecl? n = some md) →
      E.execV env v mv b = .ok (v', q, mq) →
      v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ b.writes)
  | .nbaAssignL (.arrayElem name [index]) e, v', q, mq, hb, hd, h => by
      have hmd : ∃ md, E.memDecl? name = some md := by
        apply hd name
        simp [PStmt.writes, PLhs.baseNames]
      exact CoreMemDesign.execV_memory_leaf_write_set env hmd h
  | .ifStmt c y n, v', q, mq, hb, hd, h => by
      simp only [PStmt.memoryLeafB, Bool.and_eq_true] at hb
      have hdy : ∀ x ∈ y.writes, ∃ md, E.memDecl? x = some md := by
        intro x hx
        exact hd x (by simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inl hx)
      have hdn : ∀ x ∈ PStmt.optWrites n, ∃ md, E.memDecl? x = some md := by
        intro x hx
        exact hd x (by simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inr hx)
      simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
      obtain ⟨cv, -, h⟩ := h
      split at h
      · obtain ⟨hv, hq, hm⟩ := CoreMemDesign.execV_memoryLeafBody env v mv y v' q mq hb.1 hdy h
        refine ⟨hv, hq, ?_⟩
        intro u hu
        exact List.mem_append_left _ (hm u hu)
      · obtain ⟨hv, hq, hm⟩ := CoreMemDesign.execOptV_memoryLeafBody env v mv n v' q mq hb.2 hdn h
        refine ⟨hv, hq, ?_⟩
        intro u hu
        exact List.mem_append_right _ (hm u hu)
  | .block body, v', q, mq, hb, hd, h => by
      simp only [PStmt.memoryLeafB] at hb
      have hdb : ∀ x ∈ PStmt.listWrites body, ∃ md, E.memDecl? x = some md := by
        intro x hx
        exact hd x (by simpa [PStmt.writes] using hx)
      exact CoreMemDesign.execListV_memoryLeafBody env v mv body v' q mq hb hdb h
  | .nbaAssign .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.ident _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.bitSel _ _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.partSel _ _ _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.arrayPart _ _ _ _ _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.aggregateMember _ _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .nbaAssignL (.concat _) _, v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .blockingAssign .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .blockingAssignL .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .caseStmt .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .forLoop .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .localDecl .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .automaticDecl .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb
  | .unsupported .., v', q, mq, hb, hd, h => by simp [PStmt.memoryLeafB] at hb

theorem CoreMemDesign.execOptV_memoryLeafBody {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (o : Option PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      PStmt.optMemoryLeafB o = true →
      (∀ n ∈ PStmt.optWrites o, ∃ md, E.memDecl? n = some md) →
      E.execOptV env v mv o = .ok (v', q, mq) →
      v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ PStmt.optWrites o)
  | none, v', q, mq, _, _, h => by
      simp only [CoreMemDesign.execOptV, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp⟩
  | some s, v', q, mq, hb, hd, h => by
      simp only [CoreMemDesign.execOptV] at h
      exact CoreMemDesign.execV_memoryLeafBody env v mv s v' q mq hb hd h

theorem CoreMemDesign.execListV_memoryLeafBody {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (bs : List PStmt) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      PStmt.listMemoryLeafB bs = true →
      (∀ n ∈ PStmt.listWrites bs, ∃ md, E.memDecl? n = some md) →
      E.execListV env v mv bs = .ok (v', q, mq) →
      v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ PStmt.listWrites bs)
  | [], v', q, mq, _, _, h => by
      simp only [CoreMemDesign.execListV, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp⟩
  | s :: ss, v', q, mq, hb, hd, h => by
      simp only [PStmt.listMemoryLeafB, Bool.and_eq_true] at hb
      have hds : ∀ x ∈ s.writes, ∃ md, E.memDecl? x = some md := by
        intro x hx
        exact hd x (by simp only [PStmt.listWrites, List.mem_append]; exact Or.inl hx)
      have hdss : ∀ x ∈ PStmt.listWrites ss, ∃ md, E.memDecl? x = some md := by
        intro x hx
        exact hd x (by simp only [PStmt.listWrites, List.mem_append]; exact Or.inr hx)
      simp only [CoreMemDesign.execListV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨⟨v1, a, ma⟩, h1, ⟨v2, b, mb⟩, h2, hq⟩ := h
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      obtain ⟨hv1, ha, hma⟩ := CoreMemDesign.execV_memoryLeafBody env v mv s v1 a ma hb.1 hds h1
      rw [hv1] at h2
      obtain ⟨hv2, hb', hmb⟩ := CoreMemDesign.execListV_memoryLeafBody env v mv ss v2 b mb hb.2 hdss h2
      refine ⟨hv2, by simp [ha, hb'], ?_⟩
      intro u hu
      simp only [PStmt.listWrites, List.mem_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (hma u hu)
      · exact Or.inr (hmb u hu)
end

/-! Case-arm receipt for the established memory-leaf body profile. -/
theorem CoreMemDesign.execItemsV_memoryLeafBody_receipt {E : CoreMemDesign}
    (env : IEnv) (v : SvState) (mv : MemV) (sv : LVec) (mode : CaseMode) :
    ∀ (items : List (List PExpr × PStmt)) (dflt : Res ExecV) (res : ExecV) {D : List String},
      (∀ item ∈ items, item.2.memoryLeafB = true) →
      (∀ n ∈ PStmt.itemsWrites items, ∃ md, E.memDecl? n = some md) →
      (∀ r, dflt = .ok r → r.1 = v ∧ r.2.1 = [] ∧
        (∀ u ∈ r.2.2, u.1 ∈ D)) →
      E.execItemsV env v mv sv mode items dflt = .ok res →
      res.1 = v ∧ res.2.1 = [] ∧
        (∀ u ∈ res.2.2, u.1 ∈ PStmt.itemsWrites items ++ D)
  | [], dflt, res, D, hbody, hdecl, hdflt, h => by
      simp only [CoreMemDesign.execItemsV] at h
      obtain ⟨hv, hq, hm⟩ := hdflt res h
      exact ⟨hv, hq, by simpa [PStmt.itemsWrites] using hm⟩
  | (patterns, body) :: rest, dflt, res, D, hbody, hdecl, hdflt, h => by
      have hbody' : body.memoryLeafB = true := hbody (patterns, body) (by simp)
      have hdecl' : ∀ n ∈ body.writes, ∃ md, E.memDecl? n = some md := by
        intro n hn
        exact hdecl n (by simp only [PStmt.itemsWrites, List.mem_append]; exact Or.inl hn)
      have hrest : ∀ item ∈ rest, item.2.memoryLeafB = true := by
        intro item hi
        exact hbody item (by simp [hi])
      have hdeclRest : ∀ n ∈ PStmt.itemsWrites rest, ∃ md, E.memDecl? n = some md := by
        intro n hn
        exact hdecl n (by simp only [PStmt.itemsWrites, List.mem_append]; exact Or.inr hn)
      simp only [CoreMemDesign.execItemsV, Res.bind_eq_ok] at h
      obtain ⟨vals, -, h⟩ := h
      split at h
      · obtain ⟨hv, hq, hm⟩ := CoreMemDesign.execV_memoryLeafBody env v mv body res.1 res.2.1 res.2.2
          hbody' hdecl' h
        exact ⟨hv, hq, by
          intro u hu
          exact List.mem_append_left _ (List.mem_append_left _ (hm u hu))⟩
      · obtain ⟨hv, hq, hm⟩ := CoreMemDesign.execItemsV_memoryLeafBody_receipt env v mv sv mode rest dflt res
          hrest hdeclRest hdflt h
        exact ⟨hv, hq, by
          intro u hu
          simpa [PStmt.itemsWrites] using
            (List.mem_append_right (PStmt.writes body) (hm u hu))⟩

theorem CoreMemDesign.execV_case_memoryLeafBody {E : CoreMemDesign}
    (env : IEnv) (v : SvState) (mv : MemV) {subject : PExpr}
    {items : List (List PExpr × PStmt)} {d : Option PStmt} {mode : CaseMode} {check : CaseCheck}
    {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (hitems : ∀ item ∈ items, item.2.memoryLeafB = true)
    (hdecl : ∀ n ∈ (PStmt.caseStmt subject items d mode check).writes,
      ∃ md, E.memDecl? n = some md)
    (hdflt : PStmt.optMemoryLeafB d = true)
    (h : E.execV env v mv (.caseStmt subject items d mode check) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧
      (∀ u ∈ mq, u.1 ∈ (PStmt.caseStmt subject items d mode check).writes) := by
  have hdi : ∀ n ∈ PStmt.itemsWrites items, ∃ md, E.memDecl? n = some md := by
    intro n hn
    exact hdecl n (by simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inl hn)
  have hdd : ∀ n ∈ PStmt.optWrites d, ∃ md, E.memDecl? n = some md := by
    intro n hn
    exact hdecl n (by simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inr hn)
  have hdfltRun : ∀ r, E.execOptV env v mv d = .ok r →
      r.1 = v ∧ r.2.1 = [] ∧ (∀ u ∈ r.2.2, u.1 ∈ PStmt.optWrites d) := by
    intro r hr
    exact CoreMemDesign.execOptV_memoryLeafBody env v mv d r.1 r.2.1 r.2.2 hdflt hdd hr
  have hitemsRun : ∀ sv res,
      E.execItemsV env v mv sv mode items (E.execOptV env v mv d) = .ok res →
      res.1 = v ∧ res.2.1 = [] ∧
        (∀ u ∈ res.2.2, u.1 ∈ PStmt.itemsWrites items ++ PStmt.optWrites d) := by
    intro sv' res' hr
    exact CoreMemDesign.execItemsV_memoryLeafBody_receipt env v mv sv' mode items
      (E.execOptV env v mv d) res' hitems hdi hdfltRun hr
  simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
  obtain ⟨sv', -, h⟩ := h
  cases check
  case none =>
    obtain ⟨hv, hq, hm⟩ := hitemsRun sv' (v', q, mq) h
    exact ⟨hv, hq, by simpa [PStmt.writes] using hm⟩
  all_goals
    simp only [Res.bind_eq_ok] at h
    obtain ⟨n, -, h⟩ := h
    split at h
    · obtain ⟨hv, hq, hm⟩ := hitemsRun sv' (v', q, mq) h
      exact ⟨hv, hq, by simpa [PStmt.writes] using hm⟩
    · simp at h

mutual
theorem PStmt.memoryLeafB_loopBodyB : ∀ (s : PStmt),
    s.memoryLeafB = true → s.loopBodyB = true
  | .nbaAssignL (.arrayElem _ [_]) _, h => by
      simp [PStmt.memoryLeafB, PStmt.loopBodyB] at h ⊢
  | .ifStmt _ y n, h => by
      simp only [PStmt.memoryLeafB, Bool.and_eq_true] at h
      simp only [PStmt.loopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.memoryLeafB_loopBodyB y h.1, PStmt.optMemoryLeafB_loopBodyB n h.2⟩
  | .block body, h => by
      simp only [PStmt.memoryLeafB] at h
      simpa [PStmt.loopBodyB] using PStmt.listMemoryLeafB_loopBodyB body h
  | .nbaAssign .., h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.ident _) _, h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.bitSel _ _) _, h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.partSel _ _ _) _, h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.arrayPart _ _ _ _ _) _, h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.aggregateMember _ _) _, h => by simp [PStmt.memoryLeafB] at h
  | .nbaAssignL (.concat _) _, h => by simp [PStmt.memoryLeafB] at h
  | .blockingAssign .., h => by simp [PStmt.memoryLeafB] at h
  | .blockingAssignL .., h => by simp [PStmt.memoryLeafB] at h
  | .caseStmt .., h => by simp [PStmt.memoryLeafB] at h
  | .forLoop .., h => by simp [PStmt.memoryLeafB] at h
  | .localDecl .., h => by simp [PStmt.memoryLeafB] at h
  | .automaticDecl .., h => by simp [PStmt.memoryLeafB] at h
  | .unsupported .., h => by simp [PStmt.memoryLeafB] at h

theorem PStmt.optMemoryLeafB_loopBodyB : ∀ (o : Option PStmt),
    PStmt.optMemoryLeafB o = true → PStmt.optLoopBodyB o = true
  | none, _ => rfl
  | some s, h => by
      simpa [PStmt.optMemoryLeafB, PStmt.optLoopBodyB] using PStmt.memoryLeafB_loopBodyB s h

theorem PStmt.listMemoryLeafB_loopBodyB : ∀ (xs : List PStmt),
    PStmt.listMemoryLeafB xs = true → PStmt.listLoopBodyB xs = true
  | [], _ => rfl
  | s :: ss, h => by
      simp only [PStmt.listMemoryLeafB, Bool.and_eq_true] at h
      simp only [PStmt.listLoopBodyB, Bool.and_eq_true]
      exact ⟨PStmt.memoryLeafB_loopBodyB s h.1, PStmt.listMemoryLeafB_loopBodyB ss h.2⟩
end

theorem CoreMemDesign.execV_forLoop_memoryLeafBody
    {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {it : String} {init condition step : PExpr} {body : PStmt} {values : List Int}
    (hshape : PStmt.memoryLeafB body = true)
    (hdecl : ∀ n ∈ body.writes, ∃ md, E.memDecl? n = some md)
    (hvals : forValues2 env it init condition step = .ok values)
    (hbody : ∀ i, i ∈ values → ∃ mq,
      E.execV (env.bindVal it i) v mv body = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes)) :
    ∃ mq, E.execV env v mv (.forLoop it init condition step body) = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes) := by
  classical
  let m : Int → MemQV := fun i => if hi : i ∈ values then (hbody i hi).choose else []
  have hm : ∀ i, i ∈ values →
      E.execV (env.bindVal it i) v mv body = .ok (v, [], m i) := by
    intro i hi
    simp only [m, dif_pos hi]
    exact (hbody i hi).choose_spec.1
  have hnames : ∀ i, i ∈ values → ∀ u ∈ m i, u.1 ∈ body.writes := by
    intro i hi
    simp only [m, dif_pos hi]
    exact (hbody i hi).choose_spec.2
  have hfold : ∀ (xs : List Int), xs ⊆ values →
      execLoopV v (fun i => E.execV (env.bindVal it i) v mv body) xs =
        .ok (v, [], xs.flatMap m) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons i rest ih =>
        intro hs
        have hi : i ∈ values := hs (by simp)
        have hrest : rest ⊆ values := by
          intro j hj
          exact hs (by simp [hj])
        simp only [execLoopV, hm i hi, ih hrest, Res.ok_bind, List.nil_append, List.flatMap_cons]
  have hnamesFlat : ∀ xs : List Int, xs ⊆ values →
      ∀ u ∈ xs.flatMap m, u.1 ∈ body.writes := by
    intro xs hs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        intro u hu
        simp only [List.flatMap_cons] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hnames i (hs (by simp)) u hu
        · exact ih (fun j hj => hs (by simp [hj])) u hu
  have hloop := PStmt.memoryLeafB_loopBodyB body hshape
  simp only [CoreMemDesign.execV, hloop, ↓reduceIte, hvals]
  refine ⟨values.flatMap m, hfold values (by intro i hi; exact hi), ?_⟩
  exact hnamesFlat values (by intro i hi; exact hi)

/-! A successful loop run contains a successful body run at every produced
    iterator value.  This inversion removes the last semantic premise from
    the memory-leaf loop frame at an edge boundary. -/
theorem CoreMemDesign.execV_forLoop_memoryLeafBody_of_success
    {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {it : String} {init condition step : PExpr} {body : PStmt}
    (hshape : PStmt.memoryLeafB body = true)
    (hdecl : ∀ n ∈ body.writes, ∃ md, E.memDecl? n = some md)
    {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (h : E.execV env v mv (.forLoop it init condition step body) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ body.writes) := by
  have hloop : PStmt.loopBodyB body = true := PStmt.memoryLeafB_loopBodyB body hshape
  have horig := h
  simp only [CoreMemDesign.execV, hloop, ↓reduceIte] at h
  cases hvals : forValues2 env it init condition step with
  | timeout => simp [hvals] at h
  | unsupported msg => simp [hvals] at h
  | ok values =>
      simp only [hvals, ↓reduceIte] at h
      have hsteps : ∀ (xs : List Int) (r : ExecV),
          execLoopV v (fun i => E.execV (env.bindVal it i) v mv body) xs = .ok r →
          ∀ i, i ∈ xs → ∃ rr, E.execV (env.bindVal it i) v mv body = .ok rr := by
        intro xs
        induction xs with
        | nil =>
            intro r hr i hi
            simp at hi
        | cons x xs ih =>
            intro r hr i hi
            simp only [execLoopV, Res.bind_eq_ok, Res.ok.injEq] at hr
            obtain ⟨a, ha, b, hb, rfl⟩ := hr
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hi
            · exact ⟨a, ha⟩
            · exact ih b hb i hi
      have hbody : ∀ i, i ∈ values → ∃ mqi,
          E.execV (env.bindVal it i) v mv body = .ok (v, [], mqi) ∧
            (∀ u ∈ mqi, u.1 ∈ body.writes) := by
        intro i hi
        obtain ⟨rr, hrr⟩ := hsteps values (v', q, mq) h i hi
        rcases rr with ⟨rv, rq, rm⟩
        obtain ⟨hvi, hqi, hmi⟩ := CoreMemDesign.execV_memoryLeafBody
          (E := E) (env.bindVal it i) v mv body rv rq rm hshape hdecl hrr
        rw [hvi, hqi] at hrr
        exact ⟨rm, hrr, hmi⟩
      obtain ⟨mq', hcanon, hnames⟩ := CoreMemDesign.execV_forLoop_memoryLeafBody
        env v mv hshape hdecl hvals hbody
      obtain ⟨rfl, rfl, rfl⟩ := Res.ok.inj (hcanon.symm.trans horig)
      exact ⟨rfl, rfl, hnames⟩

theorem CoreMemDesign.execV_if_forLoop_memoryLeafBody_of_success
    {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {guard : PExpr} {it : String} {init condition step : PExpr} {body : PStmt}
    (hshape : PStmt.memoryLeafB body = true)
    (hdecl : ∀ n ∈ (PStmt.ifStmt guard (.forLoop it init condition step body) none).writes,
      ∃ md, E.memDecl? n = some md)
    {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (h : E.execV env v mv
        (.ifStmt guard (.forLoop it init condition step body) none) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ body.writes) := by
  have hloop : PStmt.loopBodyB body = true := PStmt.memoryLeafB_loopBodyB body hshape
  simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
  obtain ⟨cv, -, h⟩ := h
  split at h
  · cases hvals : forValues2 env it init condition step with
    | timeout => simp [hvals] at h
    | unsupported msg => simp [hvals] at h
    | ok values =>
        have hdeclBody : ∀ n ∈ body.writes, ∃ md, E.memDecl? n = some md := by
          intro n hn
          exact hdecl n (by
            simp only [PStmt.writes, PStmt.optWrites, List.mem_append]
            exact Or.inl hn)
        apply CoreMemDesign.execV_forLoop_memoryLeafBody_of_success
          (it := it) (init := init) (condition := condition) (step := step)
          (body := body) env v mv hshape hdeclBody
        simpa [CoreMemDesign.execV, hloop, hvals] using h
  · simp only [CoreMemDesign.execOptV, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp⟩

/-! A reset arm commonly wraps the memory loop in a one-sided conditional.
    This adapter follows the real `execV` branch and keeps the declaration
    premise source-shaped. -/
theorem CoreMemDesign.execV_if_forLoop_memoryLeafBody
    {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {guard : PExpr} {it : String} {init condition step : PExpr} {body : PStmt}
    {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (hshape : PStmt.memoryLeafB body = true)
    (hdecl : ∀ n ∈ (PStmt.ifStmt guard (.forLoop it init condition step body) none).writes,
      ∃ md, E.memDecl? n = some md)
    {values : List Int}
    (hvals : forValues2 env it init condition step = .ok values)
    (hbody : ∀ i, i ∈ values → ∃ mq,
      E.execV (env.bindVal it i) v mv body = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes))
    (h : E.execV env v mv
        (.ifStmt guard (.forLoop it init condition step body) none) = .ok (v', q, mq)) :
    v' = v ∧ q = [] ∧ (∀ u ∈ mq, u.1 ∈ body.writes) := by
  have hloop : PStmt.loopBodyB body = true := PStmt.memoryLeafB_loopBodyB body hshape
  simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
  obtain ⟨cv, -, h⟩ := h
  split at h
  · obtain ⟨mq', hq', hm'⟩ := CoreMemDesign.execV_forLoop_memoryLeafBody
      env v mv hshape
      (by
        intro n hn
        exact hdecl n (by
          simp only [PStmt.writes, PStmt.optWrites, List.mem_append]
          exact Or.inl hn)) hvals hbody
    rw [hvals] at h
    simp [CoreMemDesign.execV, hloop, hvals] at hq'
    obtain ⟨rfl, rfl, rfl⟩ := Res.ok.inj (hq'.symm.trans h)
    exact ⟨rfl, rfl, hm'⟩
  · simp only [CoreMemDesign.execOptV, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp⟩

/-! A procedural loop receipt packages the per-iteration memory evaluator
    facts into the exact flat-map queue produced by `execV_forLoop_memory`. -/
theorem CoreMemDesign.execV_forLoop_memory_records {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {it : String} {init condition step : PExpr} {body : PStmt} {values : List Int}
    (hloop : PStmt.loopBodyB body = true)
    (hvals : forValues2 env it init condition step = .ok values)
    (hbody : ∀ i, ∃ mq, E.execV (env.bindVal it i) v mv body = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes)) :
    ∃ mq, E.execV env v mv (.forLoop it init condition step body) = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes) := by
  classical
  let m : Int → MemQV := fun i => (hbody i).choose
  have hm : ∀ i, E.execV (env.bindVal it i) v mv body = .ok (v, [], m i) := by
    intro i
    exact (hbody i).choose_spec.1
  have hnames : ∀ i u, u ∈ m i → u.1 ∈ body.writes := by
    intro i u hu
    exact (hbody i).choose_spec.2 u hu
  have hflat : ∀ xs : List Int, ∀ u, u ∈ xs.flatMap m → u.1 ∈ body.writes := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        intro u hu
        simp only [List.flatMap_cons] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hnames i u hu
        · exact ih u hu
  refine ⟨values.flatMap m, CoreMemDesign.execV_forLoop_memory env v mv m hm hloop hvals, ?_⟩
  exact hflat values

/-! The parser-native loop predicate supplies the evaluator's body gate. -/
theorem CoreMemDesign.execV_forLoop_memory_records_of_loopNbaMemory
    {E : CoreMemDesign} (env : IEnv) (v : SvState) (mv : MemV)
    {it : String} {init condition step : PExpr} {body : PStmt} {values : List Int}
    (hbodyP : PStmt.loopNbaMemory body = true)
    (hvals : forValues2 env it init condition step = .ok values)
    (hbody : ∀ i, ∃ mq, E.execV (env.bindVal it i) v mv body = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes)) :
    ∃ mq, E.execV env v mv (.forLoop it init condition step body) = .ok (v, [], mq) ∧
      (∀ u ∈ mq, u.1 ∈ body.writes) := by
  exact CoreMemDesign.execV_forLoop_memory_records env v mv
    (PStmt.loopNbaMemory_loopBodyB body hbodyP) hvals hbody

/-- Two queues writing disjoint signals commit in either order. -/
theorem commitNba2_swap {st : SvState} (hnd : (st.map Prod.fst).Nodup) {q₁ q₂ : NbaQueue2}
    (h : ∀ u ∈ q₁, ∀ u' ∈ q₂, u.1 ≠ u'.1) : commitNba2 st (q₂ ++ q₁) = commitNba2 st (q₁ ++ q₂) := by
  have := commitNba2_perm (B := fun i => if i = 0 then q₁ else if i = 1 then q₂ else [])
    (by
      intro p p' hpp u hu u' hu'
      left
      by_cases h0 : p = 0
      · subst h0
        by_cases h1 : p' = 1
        · subst h1; simp at hu hu'; exact h u hu u' hu'
        · simp [h1, show p' ≠ 0 from fun h' => hpp h'.symm] at hu'
      · by_cases h1 : p = 1
        · subst h1
          by_cases h0' : p' = 0
          · subst h0'; simp at hu hu'; exact fun he => h u' hu' u hu he.symm
          · simp [h0', show p' ≠ 1 from fun h' => hpp h'.symm] at hu'
        · simp [h0, h1] at hu)
    (l := [1, 0]) (l' := [0, 1]) (List.Perm.swap 0 1 []) (by decide) hnd
  simpa using this

/-- The scalar updates a process issues in the edge pass on the views `v`, `mv` (none if it is not an edge process or
does not fire). -/
def CoreMemDesign.procQ (E : CoreMemDesign) (before after v : SvState) (mv : MemV) : CoreMemProc → Res NbaQueue2
  | .edge p => if p.fires before after then do
      let r ← E.execV E.env v mv p.body
      .ok r.2.1
    else .ok []
  | .event evs body =>
      match coreMemEventEdge? evs body with
      | some p => if p.fires before after then do
          let r ← E.execV E.env v mv p.body
          .ok r.2.1
        else .ok []
      | none => .ok []
  | _ => .ok []

theorem CoreMemDesign.procQ_of_edge? {E : CoreMemDesign} {before after v : SvState} {mv : MemV} {p : CoreMemProc}
    {f : CoreMemEdge} (h : p.edge? = some f) :
    E.procQ before after v mv p = if f.fires before after then do
        let r ← E.execV E.env v mv f.body
        .ok r.2.1
      else .ok [] := by
  cases p with
  | edge g =>
      simp only [CoreMemProc.edge?, Option.some.injEq] at h
      subst h
      rfl
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemDesign.procQ, h]
  | _ => exact absurd h (by simp [CoreMemProc.edge?])

theorem CoreMemDesign.procQ_of_none {E : CoreMemDesign} {before after v : SvState} {mv : MemV} {p : CoreMemProc}
    (h : p.edge? = none) : E.procQ before after v mv p = .ok [] := by
  cases p with
  | edge g => exact absurd h (by simp [CoreMemProc.edge?])
  | event evs body =>
      simp only [CoreMemProc.edge?] at h
      simp only [CoreMemDesign.procQ, h]
  | _ => rfl

/-- The edge pass over `p :: rest`, `p` in `nbaWhole` form: `p`'s updates (of signals `p` drives, no memory record),
then the pass over `rest` on the same view. -/
theorem CoreMemDesign.edgesV_cons_inv {E : CoreMemDesign} {before after v : SvState} {mv : MemV} {p : CoreMemProc}
    {rest : List CoreMemProc} (hp : p.nbaWholeP = true) {r : ExecV}
    (h : E.edgesV before after v mv (p :: rest) = .ok r) :
    ∃ qp rr, E.procQ before after v mv p = .ok qp ∧ (∀ u ∈ qp, u.1 ∈ p.targets) ∧
      E.edgesV before after v mv rest = .ok rr ∧ r = (rr.1, qp ++ rr.2.1, rr.2.2) := by
  cases hpe : p.edge? with
  | none =>
      rw [CoreMemDesign.edgesV_cons_none hpe] at h
      exact ⟨[], r, CoreMemDesign.procQ_of_none hpe, by simp, h, by simp⟩
  | some f =>
      rw [CoreMemDesign.edgesV_cons_some hpe] at h
      rw [CoreMemDesign.procQ_of_edge? hpe, CoreMemProc.targets_of_edge? hpe]
      rw [CoreMemProc.nbaWholeP_of_edge? hpe] at hp
      split at h
      · rename_i hf
        simp only [Res.bind_eq_ok, Res.ok.injEq] at h
        obtain ⟨⟨v1, a, ma⟩, h1, rr, h2, rfl⟩ := h
        obtain ⟨rfl, ha, rfl⟩ := CoreMemDesign.execV_nbaWhole v mv f.body v1 a ma hp h1
        exact ⟨a, rr, by simp [hf, h1], fun u hu => by simp [List.mem_eraseDups, ha u hu], h2, by simp⟩
      · rename_i hf
        exact ⟨[], r, by simp [hf], by simp, h, by simp⟩

/-! A local decomposition for an edge body whose evaluator leaves the view alone.  The
 two queue components are retained separately so scalar and memory commits can be
 framed independently. -/
theorem CoreMemDesign.edgesV_cons_local {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    {p : CoreMemProc} {rest : List CoreMemProc} {r : ExecV}
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes))
    (h : E.edgesV before after v mv (p :: rest) = .ok r) :
    ∃ q mq rr, E.edgesV before after v mv rest = .ok rr ∧
      r = (rr.1, q ++ rr.2.1, mq ++ rr.2.2) ∧
      (∀ u ∈ q, u.1 ∈ p.targets) ∧ (∀ u ∈ mq, u.1 ∈ p.targets) := by
  cases hpe : p.edge? with
  | none =>
      rw [CoreMemDesign.edgesV_cons_none hpe] at h
      exact ⟨[], [], r, h, by simp, by simp, by simp⟩
  | some f =>
      rw [CoreMemDesign.edgesV_cons_some hpe] at h
      split at h
      · rename_i hf
        simp only [Res.bind_eq_ok, Res.ok.injEq] at h
        obtain ⟨⟨v1, q, mq⟩, h1, rr, h2, rfl⟩ := h
        obtain ⟨hv, hq, hm⟩ := hlocal f v1 q mq h1
        subst v1
        refine ⟨q, mq, rr, h2, by simp, ?_, ?_⟩
        · intro u hu
          simp only [CoreMemProc.targets_of_edge? hpe, List.mem_eraseDups]
          exact hq u hu
        · intro u hu
          simp only [CoreMemProc.targets_of_edge? hpe, List.mem_eraseDups]
          exact hm u hu
      · rename_i hf
        exact ⟨[], [], r, h, by simp, by simp, by simp⟩

/-! The same head decomposition retains the source-shaped evaluator receipt.
    This is the boundary needed by a permutation induction over mixed scalar
    and memory NBA bodies. -/
theorem CoreMemDesign.edgesV_cons_receipt {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    {p : CoreMemProc} {rest : List CoreMemProc} {r : ExecV}
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes))
    (h : E.edgesV before after v mv (p :: rest) = .ok r) :
    ∃ q mq rr, E.edgesV before after v mv rest = .ok rr ∧
      r = (rr.1, q ++ rr.2.1, mq ++ rr.2.2) ∧
      (∀ u ∈ q, u.1 ∈ p.targets) ∧ (∀ u ∈ mq, u.1 ∈ p.targets) ∧
      (p.edge? = none ∧ q = [] ∧ mq = [] ∨
        (∃ f, p.edge? = some f ∧ f.fires before after = false ∧ q = [] ∧ mq = []) ∨
        (∃ f, p.edge? = some f ∧ f.fires before after = true ∧
          E.execV E.env v mv f.body = .ok (v, q, mq))) := by
  cases hpe : p.edge? with
  | none =>
      rw [CoreMemDesign.edgesV_cons_none hpe] at h
      exact ⟨[], [], r, h, by simp, by simp, by simp,
        Or.inl ⟨by simpa [hpe], rfl, rfl⟩⟩
  | some f =>
      rw [CoreMemDesign.edgesV_cons_some hpe] at h
      split at h
      · rename_i hf
        simp only [Res.bind_eq_ok, Res.ok.injEq] at h
        obtain ⟨⟨v1, q, mq⟩, h1, rr, h2, rfl⟩ := h
        obtain ⟨hv, -, -⟩ := hlocal f v1 q mq h1
        subst v1
        exact ⟨q, mq, rr, h2, by simp,
          (fun u hu => by
            rw [CoreMemProc.targets_of_edge? hpe]
            simp only [List.mem_eraseDups]
            exact (hlocal f v q mq h1).2.1 u hu),
          (fun u hu => by
            rw [CoreMemProc.targets_of_edge? hpe]
            simp only [List.mem_eraseDups]
            exact (hlocal f v q mq h1).2.2 u hu),
          Or.inr (Or.inr ⟨f, by simpa [hpe], hf, h1⟩)⟩
      · rename_i hf
        have hf' : f.fires before after = false := by
          cases hfire : f.fires before after <;> simp_all
        exact ⟨[], [], r, h, by simp, by simp, by simp,
          Or.inr (Or.inl ⟨f, by simpa [hpe], hf', rfl, rfl⟩)⟩

theorem CoreMemDesign.edgesV_cons_mk_receipt {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    {p : CoreMemProc} {rest : List CoreMemProc} {q : NbaQueue2} {mq : MemQV} {rr : ExecV}
    (h1 : E.edgesV before after v mv rest = .ok rr)
    (he : p.edge? = none ∧ q = [] ∧ mq = [] ∨
      (∃ f, p.edge? = some f ∧ f.fires before after = false ∧ q = [] ∧ mq = []) ∨
      (∃ f, p.edge? = some f ∧ f.fires before after = true ∧
        E.execV E.env v mv f.body = .ok (v, q, mq))) :
    E.edgesV before after v mv (p :: rest) = .ok (rr.1, q ++ rr.2.1, mq ++ rr.2.2) := by
  rcases he with ⟨hnone, rfl, rfl⟩ | ⟨⟨f, hpe, hf, rfl, rfl⟩⟩ | ⟨f, hpe, hf, hb⟩
  · rw [CoreMemDesign.edgesV_cons_none hnone]
    simpa using h1
  · rw [CoreMemDesign.edgesV_cons_some hpe]
    simp [hf, h1]
  · rw [CoreMemDesign.edgesV_cons_some hpe]
    simp [hf, hb, h1]

theorem CoreMemDesign.edgesV_view_memory {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes)) :
    ∀ {ps : List CoreMemProc}, (∀ p ∈ ps, p.nbaEdgeP = true) → ∀ {r : ExecV},
      E.edgesV before after v mv ps = .ok r → r.1 = v
  | [], _, r, h => by
      simp only [CoreMemDesign.edgesV, Res.ok.injEq] at h
      subst h
      rfl
  | p :: rest, hw, r, h => by
      obtain ⟨_, _, rr, hrest, rfl, -, -, -⟩ :=
        CoreMemDesign.edgesV_cons_receipt hlocal h
      simpa using CoreMemDesign.edgesV_view_memory hlocal
        (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hrest

/-! The permutation induction for the memory-aware NBA class.  Its only
    evaluator premise is the frame receipt above, so the theorem remains
    attached to the real `edgesV` executor and does not infer a run from the
    admission predicate. -/
theorem CoreMemDesign.edgesV_perm_memory {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes) ) :
    ∀ {ps ps' : List CoreMemProc}, ps.Perm ps' → (∀ p ∈ ps, p.nbaEdgeP = true) →
      (ps.flatMap CoreMemProc.targets).Nodup → ∀ {r : ExecV},
      E.edgesV before after v mv ps = .ok r →
      r.1 = v ∧ ∃ r', E.edgesV before after v mv ps' = .ok r' ∧ r'.1 = v ∧
        (∀ st : SvState, (st.map Prod.fst).Nodup →
          commitNba2 st r'.2.1 = commitNba2 st r.2.1) ∧
        (∀ mv0 : MemV, commitMemV mv0 r'.2.2 = commitMemV mv0 r.2.2) := by
  intro ps ps' hperm
  induction hperm with
  | nil =>
      intro _ _ r h
      simp only [CoreMemDesign.edgesV, Res.ok.injEq] at h
      subst h
      exact ⟨rfl, _, rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | cons x _ ih =>
      intro hw hnd r h
      have hnd' := (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).2.1
      have hx := hw x (by simp)
      obtain ⟨qx, mx, rr, hrest, rfl, hqx, hmx, hcase⟩ :=
        CoreMemDesign.edgesV_cons_receipt hlocal h
      obtain ⟨hv2, r', h', hv2', hc, hm⟩ :=
        ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) hnd' hrest
      refine ⟨hv2, (r'.1, qx ++ r'.2.1, mx ++ r'.2.2),
        CoreMemDesign.edgesV_cons_mk_receipt h' hcase, hv2', ?_, ?_⟩
      · intro st hst
        calc
          commitNba2 st (qx ++ r'.2.1) = commitNba2 (commitNba2 st qx) r'.2.1 := by
            rw [commitNba2_append]
          _ = commitNba2 (commitNba2 st qx) rr.2.1 :=
            hc _ (by rw [keys_commitNba2]; exact hst)
          _ = commitNba2 st (qx ++ rr.2.1) := by
            rw [commitNba2_append]
      · intro mv0
        calc
          commitMemV mv0 (mx ++ r'.2.2) = commitMemV (commitMemV mv0 mx) r'.2.2 := by
            rw [commitMemV_append]
          _ = commitMemV (commitMemV mv0 mx) rr.2.2 := hm (commitMemV mv0 mx)
          _ = commitMemV mv0 (mx ++ rr.2.2) := by
            rw [commitMemV_append]
  | swap x y l =>
      intro hw hnd r h
      have hy := hw y (by simp)
      have hx := hw x (by simp)
      have hl : ∀ p ∈ l, p.nbaEdgeP = true := fun p hp => hw p (by simp [hp])
      obtain ⟨qy, my, r1, h1, rfl, hqy, hmy, hcaseY⟩ :=
        CoreMemDesign.edgesV_cons_receipt hlocal h
      obtain ⟨qx, mx, r2, h2, rfl, hqx, hmx, hcaseX⟩ :=
        CoreMemDesign.edgesV_cons_receipt hlocal h1
      have hv2 := CoreMemDesign.edgesV_view_memory hlocal hl h2
      refine ⟨hv2, (r2.1, qx ++ (qy ++ r2.2.1), mx ++ (my ++ r2.2.2)), ?_, hv2, ?_, ?_⟩
      · exact CoreMemDesign.edgesV_cons_mk_receipt
          (CoreMemDesign.edgesV_cons_mk_receipt h2 hcaseY) hcaseX
      · intro st hst
        simp only [Prod.fst, Prod.snd]
        have hdisjS : ∀ u ∈ qx, ∀ u' ∈ qy, u.1 ≠ u'.1 := by
          simp only [List.flatMap_cons] at hnd
          have h3 := (List.nodup_append.mp hnd).2.2
          intro u hu u' hu' he
          exact h3 u'.1 (hqy u' hu') u.1 (List.mem_append_left _ (hqx u hu)) he.symm
        rw [← List.append_assoc, ← List.append_assoc, commitNba2_append st (qx ++ qy),
          commitNba2_append st (qy ++ qx), commitNba2_swap hst hdisjS]
      · intro mv0
        simp only [Prod.fst, Prod.snd]
        have hdisjM : ∀ u ∈ mx, ∀ u' ∈ my, u.1 ≠ u'.1 := by
          simp only [List.flatMap_cons] at hnd
          have h3 := (List.nodup_append.mp hnd).2.2
          intro u hu u' hu' he
          exact h3 u'.1 (hmy u' hu') u.1 (List.mem_append_left _ (hmx u hu)) he.symm
        rw [← List.append_assoc, ← List.append_assoc, commitMemV_append (mv := mv0) (mx ++ my),
          commitMemV_append (mv := mv0) (my ++ mx), commitMemV_swap hdisjM]
  | trans h₁₂ _ ih₁ ih₂ =>
      intro hw hnd r h
      obtain ⟨hv, r₁, h₁, hv₁, hc₁, hm₁⟩ := ih₁ hw hnd h
      obtain ⟨-, r₂, h₂, hv₂, hc₂, hm₂⟩ :=
        ih₂ (fun p hp => hw p (h₁₂.mem_iff.mpr hp))
          ((List.Perm.flatMap_right _ h₁₂).nodup_iff.mp hnd) h₁
      refine ⟨hv, r₂, h₂, hv₂, ?_, ?_⟩
      · intro st hst
        exact (hc₂ st hst).trans (hc₁ st hst)
      · intro mv0
        exact (hm₂ mv0).trans (hm₁ mv0)

/-- Mixed scalar and memory NBA queues commute when their target names are disjoint.
This is the commit-side diamond used by the memory-aware edge-order route. -/
theorem commitMixed_swap {st : SvState} (hnd : (st.map Prod.fst).Nodup)
    {mv : MemV} {q₁ q₂ : NbaQueue2} {m₁ m₂ : MemQV}
    (hs : ∀ u ∈ q₁, ∀ u' ∈ q₂, u.1 ≠ u'.1)
    (hm : ∀ u ∈ m₁, ∀ u' ∈ m₂, u.1 ≠ u'.1) :
    commitNba2 st (q₁ ++ q₂) = commitNba2 st (q₂ ++ q₁) ∧
      commitMemV mv (m₁ ++ m₂) = commitMemV mv (m₂ ++ m₁) := by
  have hs' := commitNba2_swap (st := st) hnd hs
  have hm' := commitMemV_swap (mv := mv) hm
  exact ⟨hs'.symm, hm'⟩

/-- The converse of `edgesV_cons_inv`. -/
theorem CoreMemDesign.edgesV_cons_mk {E : CoreMemDesign} {before after v : SvState} {mv : MemV} {p : CoreMemProc}
    {rest : List CoreMemProc} (hp : p.nbaWholeP = true) {qp : NbaQueue2} {rr : ExecV}
    (h1 : E.procQ before after v mv p = .ok qp) (h2 : E.edgesV before after v mv rest = .ok rr) :
    E.edgesV before after v mv (p :: rest) = .ok (rr.1, qp ++ rr.2.1, rr.2.2) := by
  cases hpe : p.edge? with
  | none =>
      rw [CoreMemDesign.procQ_of_none hpe] at h1
      simp only [Res.ok.injEq] at h1
      subst h1
      simp [CoreMemDesign.edgesV_cons_none hpe, h2]
  | some f =>
      rw [CoreMemDesign.procQ_of_edge? hpe] at h1
      rw [CoreMemProc.nbaWholeP_of_edge? hpe] at hp
      rw [CoreMemDesign.edgesV_cons_some hpe]
      split at h1
      · rename_i hf
        simp only [Res.bind_eq_ok, Res.ok.injEq] at h1
        obtain ⟨⟨v1, a, ma⟩, ha, rfl⟩ := h1
        obtain ⟨rfl, -, rfl⟩ := CoreMemDesign.execV_nbaWhole v mv f.body v1 a ma hp ha
        simp [hf, ha, h2]
      · rename_i hf
        simp only [Res.ok.injEq] at h1
        subst h1
        simp [hf, h2]

/-- An edge pass over `nbaWhole` processes leaves the view alone and issues no memory record. -/
theorem CoreMemDesign.edgesV_view {E : CoreMemDesign} {before after v : SvState} {mv : MemV} :
    ∀ {ps : List CoreMemProc}, (∀ p ∈ ps, p.nbaWholeP = true) → ∀ {r : ExecV},
      E.edgesV before after v mv ps = .ok r → r.1 = v ∧ r.2.2 = []
  | [], _, r, h => by
      simp only [CoreMemDesign.edgesV, Res.ok.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | p :: rest, hw, r, h => by
      obtain ⟨qp, rr, -, -, h2, rfl⟩ := CoreMemDesign.edgesV_cons_inv (hw p (by simp)) h
      exact (CoreMemDesign.edgesV_view (fun q hq => hw q (List.mem_cons_of_mem _ hq)) h2 : rr.1 = v ∧ rr.2.2 = [])

/-- **THE EDGE ORDER DOES NOT MATTER** (nonblocking whole-signal bodies, one driver per signal): every permutation of
the processes gives an edge pass that succeeds when the route's succeeds, leaves the view alone, issues no memory
record, and commits to the same view from every state with distinct names. -/
theorem CoreMemDesign.edgesV_perm {E : CoreMemDesign} {before after v : SvState} {mv : MemV} :
    ∀ {ps ps' : List CoreMemProc}, ps.Perm ps' → (∀ p ∈ ps, p.nbaWholeP = true) →
      (ps.flatMap CoreMemProc.targets).Nodup → ∀ {r : ExecV},
      E.edgesV before after v mv ps = .ok r →
      r.1 = v ∧ r.2.2 = [] ∧ ∃ r', E.edgesV before after v mv ps' = .ok r' ∧ r'.1 = v ∧ r'.2.2 = [] ∧
        ∀ st : SvState, (st.map Prod.fst).Nodup → commitNba2 st r'.2.1 = commitNba2 st r.2.1 := by
  intro ps ps' hperm
  induction hperm with
  | nil =>
      intro _ _ r h
      simp only [CoreMemDesign.edgesV, Res.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons x _ ih =>
      intro hw hnd r h
      have hnd' := (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).2.1
      have hx := hw x (by simp)
      obtain ⟨qx, rr, hqx, -, h2, rfl⟩ := CoreMemDesign.edgesV_cons_inv hx h
      obtain ⟨hv2, hm2, r', h2', hv2', hm2', hc⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) hnd' h2
      refine ⟨hv2, hm2, (r'.1, qx ++ r'.2.1, r'.2.2), CoreMemDesign.edgesV_cons_mk hx hqx h2', hv2', hm2',
        fun st hst => ?_⟩
      show commitNba2 st (qx ++ r'.2.1) = commitNba2 st (qx ++ rr.2.1)
      rw [commitNba2_append, commitNba2_append]
      exact hc _ (by rw [keys_commitNba2]; exact hst)
  | swap x y l =>
      intro hw hnd r h
      have hy := hw y (by simp)
      have hx := hw x (by simp)
      have hl : ∀ p ∈ l, p.nbaWholeP = true := fun p hp => hw p (by simp [hp])
      obtain ⟨qy, r1, hqy, hny, h1, rfl⟩ := CoreMemDesign.edgesV_cons_inv hy h
      obtain ⟨qx, r2, hqx, hnx, h2, rfl⟩ := CoreMemDesign.edgesV_cons_inv hx h1
      obtain ⟨hv2, hm2⟩ := CoreMemDesign.edgesV_view hl h2
      refine ⟨hv2, hm2, (r2.1, qx ++ (qy ++ r2.2.1), r2.2.2),
        CoreMemDesign.edgesV_cons_mk hx hqx (CoreMemDesign.edgesV_cons_mk hy hqy h2), hv2, hm2, fun st hst => ?_⟩
      have hdisj : ∀ u ∈ qx, ∀ u' ∈ qy, u.1 ≠ u'.1 := by
        simp only [List.flatMap_cons] at hnd
        have h3 := (List.nodup_append.mp hnd).2.2
        intro u hu u' hu' he
        exact h3 u'.1 (hny u' hu') u.1 (List.mem_append_left _ (hnx u hu)) he.symm
      show commitNba2 st (qx ++ (qy ++ r2.2.1)) = commitNba2 st (qy ++ (qx ++ r2.2.1))
      rw [← List.append_assoc, ← List.append_assoc, commitNba2_append st (qx ++ qy),
        commitNba2_append st (qy ++ qx), commitNba2_swap hst hdisj]
  | trans h₁₂ _ ih₁ ih₂ =>
      intro hw hnd r h
      obtain ⟨hv, hm, r₁, h₁, hv₁, hm₁, hc₁⟩ := ih₁ hw hnd h
      obtain ⟨-, -, r₂, h₂, hv₂, hm₂, hc₂⟩ := ih₂ (fun p hp => hw p (h₁₂.mem_iff.mpr hp))
        ((List.Perm.flatMap_right _ h₁₂).nodup_iff.mp hnd) h₁
      exact ⟨hv, hm, r₂, h₂, hv₂, hm₂, fun st hst => (hc₂ st hst).trans (hc₁ st hst)⟩

/-- The edge pass reads only the edge processes. -/
theorem CoreMemDesign.edgesV_filter {E : CoreMemDesign} {before after : SvState} {mv : MemV} :
    ∀ (ps : List CoreMemProc) (v : SvState),
      E.edgesV before after v mv ps = E.edgesV before after v mv (ps.filter CoreMemProc.isEdge)
  | [], _ => rfl
  | .edge f :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .assign t e :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .primitive _ _ _ :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .initial b :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .comb b :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .implicit b :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .latch b :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]
  | .event evs body :: ps, v => by
      cases hfe : coreMemEventEdge? evs body <;>
        simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, hfe, CoreMemDesign.edgesV_filter ps]
  | .unsupported k t :: ps, v => by
      simp [CoreMemDesign.edgesV, List.filter_cons, CoreMemProc.isEdge, CoreMemDesign.edgesV_filter ps]

/-- **With at most one edge process there is no order to choose**: every permutation gives the same edge pass. -/
theorem CoreMemDesign.edgesV_single {E : CoreMemDesign} {before after v : SvState} {mv : MemV}
    {ps ps' : List CoreMemProc} (hp : ps.Perm ps') (h1 : (ps.filter CoreMemProc.isEdge).length ≤ 1) :
    E.edgesV before after v mv ps' = E.edgesV before after v mv ps := by
  rw [CoreMemDesign.edgesV_filter ps', CoreMemDesign.edgesV_filter ps]
  have hp' := hp.filter CoreMemProc.isEdge
  generalize ps.filter CoreMemProc.isEdge = a at hp' h1
  generalize ps'.filter CoreMemProc.isEdge = b at hp'
  rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
  · obtain rfl := List.nil_perm.mp hp'
    rfl
  · obtain rfl := List.singleton_perm.mp hp'
    rfl
  · simp at h1

/-! Obligation wrapper for the memory-aware successor.  The caller supplies the
    evaluator frame receipt because the admission bit alone is a parser-side
    classification and does not assert that an executor run succeeded. -/
theorem CoreMemDesign.edgesV_order_memory {E : CoreMemDesign}
    (hO : E.oblEdgeOrderMemory = true)
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList)
    {before after v : SvState} {mv : MemV}
    (hv : (v.map Prod.fst).Nodup) {r : ExecV}
    (hnd : (E.processes.toList.flatMap CoreMemProc.targets).Nodup)
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes))
    (h : E.edgesV before after v mv E.processes.toList = .ok r) :
    ∃ r', E.edgesV before after v mv ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      commitMemV mv r'.2.2 = commitMemV mv r.2.2 := by
  simp only [CoreMemDesign.oblEdgeOrderMemory, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hO
  rcases hO with h1 | hw
  · exact ⟨r, by rw [CoreMemDesign.edgesV_single hσ.symm h1]; exact h, rfl, rfl⟩
  · obtain ⟨hv1, r', h', hv1', hc, hm⟩ :=
      CoreMemDesign.edgesV_perm_memory hlocal hσ.symm hw hnd h
    exact ⟨r', h', by rw [hv1', hv1]; exact hc v hv, hm mv⟩

/-! The successor obligation is now accepted at the concrete edge-order
    boundary.  The evaluator receipt remains explicit until every admitted
    memory body has a recursive proof. -/
theorem CoreMemDesign.edgesV_order_memory_seqOblIM {E : CoreMemDesign}
    (hO : E.seqOblIM = true)
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList)
    {before after v : SvState} {mv : MemV}
    (hv : (v.map Prod.fst).Nodup) {r : ExecV}
    (hnd : (E.processes.toList.flatMap CoreMemProc.targets).Nodup)
    (hlocal : ∀ (f : CoreMemEdge) (v' : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env v mv f.body = .ok (v', q, mq) →
      v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧ (∀ u ∈ mq, u.1 ∈ f.body.writes))
    (h : E.edgesV before after v mv E.processes.toList = .ok r) :
    ∃ r', E.edgesV before after v mv ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      commitMemV mv r'.2.2 = commitMemV mv r.2.2 := by
  exact CoreMemDesign.edgesV_order_memory
    (CoreMemDesign.seqOblIM_spec hO).2.2.2.2.2.1 hσ hv hnd hlocal h

/-! Parser-native receipt adapter for the exact memory-leaf body profile. -/
theorem CoreMemDesign.memoryLeaf_edge_receipt {E : CoreMemDesign}
    (env : IEnv) (v : SvState) (mv : MemV) (f : CoreMemEdge)
    (hshape : f.body.memoryLeafB = true)
    (hdecl : ∀ n ∈ f.body.writes, ∃ md, E.memDecl? n = some md)
    {v' : SvState} {q : NbaQueue2} {mq : MemQV}
    (h : E.execV env v mv f.body = .ok (v', q, mq)) :
    v' = v ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧
      (∀ u ∈ mq, u.1 ∈ f.body.writes) := by
  rcases CoreMemDesign.execV_memoryLeafBody env v mv f.body v' q mq hshape hdecl h with
    ⟨hv, hq, hm⟩
  exact ⟨hv, by simp [hq], hm⟩

theorem CoreMemDesign.edgesV_order_memory_memoryLeaf {E : CoreMemDesign}
    (hO : E.oblEdgeOrderMemory = true)
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList)
    {before after v : SvState} {mv : MemV}
    (hv : (v.map Prod.fst).Nodup) {r : ExecV}
    (hnd : (E.processes.toList.flatMap CoreMemProc.targets).Nodup)
    (hshape : ∀ f : CoreMemEdge, f.body.memoryLeafB = true)
    (hdecl : ∀ f : CoreMemEdge, ∀ n ∈ f.body.writes, ∃ md, E.memDecl? n = some md)
    (h : E.edgesV before after v mv E.processes.toList = .ok r) :
    ∃ r', E.edgesV before after v mv ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      commitMemV mv r'.2.2 = commitMemV mv r.2.2 := by
  apply CoreMemDesign.edgesV_order_memory hO hσ hv hnd
    (fun f v' q mq hr => CoreMemDesign.memoryLeaf_edge_receipt E.env v mv f
      (hshape f) (hdecl f) hr) h

/-- **THE EDGE ORDER DOES NOT MATTER, under the obligations** (rule 4): for every permutation of the processes, the
edge pass succeeds when the route's (source order) succeeds and commits to the same views. -/
theorem CoreMemDesign.edgesV_order {E : CoreMemDesign} (hO : E.seqOblI = true)
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList) {before after v : SvState} {mv : MemV}
    (hv : (v.map Prod.fst).Nodup) {r : ExecV}
    (h : E.edgesV before after v mv E.processes.toList = .ok r) :
    ∃ r', E.edgesV before after v mv ps = .ok r' ∧ commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      commitMemV mv r'.2.2 = commitMemV mv r.2.2 := by
  obtain ⟨hdr, -, -, -, -, hord, -⟩ := CoreMemDesign.seqOblI_spec hO
  simp only [CoreMemDesign.oblDrivers, CoreMemDesign.driven, decide_eq_true_eq] at hdr
  simp only [CoreMemDesign.oblEdgeOrder, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hord
  rcases hord with h1 | hw
  · exact ⟨r, by rw [CoreMemDesign.edgesV_single hσ.symm h1]; exact h, rfl, rfl⟩
  · obtain ⟨hv1, hm1, r', h', hv1', hm1', hc⟩ := CoreMemDesign.edgesV_perm hσ.symm hw (of_decide_eq_true hdr) h
    exact ⟨r', h', by rw [hv1', hv1]; exact hc v hv, by rw [hm1, hm1']⟩

#print axioms CoreMemDesign.edgesV_order

/-- Source and driver facts for the memory-aware obligation. -/
theorem CoreMemDesign.source_port_seqOblIM {E : CoreMemDesign} (hO : E.seqOblIM = true)
    {s : String} (hs : s ∈ E.sources) : (s, 1) ∈ E.inputPorts := by
  have h := (CoreMemDesign.seqOblIM_spec hO).2.2.2.1
  simp only [CoreMemDesign.oblSources, List.all_eq_true, List.contains_iff_mem] at h
  exact h s hs

theorem CoreMemDesign.source_undriven_seqOblIM {E : CoreMemDesign} (hO : E.seqOblIM = true)
    {s : String} (hs : s ∈ E.sources) : s ∉ E.driven := by
  intro hd
  have h := (CoreMemDesign.seqOblIM_spec hO).2.2.1
  simp only [CoreMemDesign.oblInputsUndriven, List.all_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq] at h
  exact h s hd s (CoreMemDesign.inputNamesL_of_ports (CoreMemDesign.source_port_seqOblIM hO hs)) rfl

/-! ## What the obligations buy: the slot's loops stop after their first round (§4.4, §4.5)

The route's slot repeats the continuous-assign pass until its view stops changing (`settleCanonical`) and the edge
round while its commit causes another edge event (`edgeQuiesce`). Under the obligations both loops stop after their
first round. One settle pass is the fixpoint (`settleV_idem`), so the region's result has the single pass's view
(`settleCanonical_seq`). No process writes an event source (the clock or an asynchronous reset: `oblNoInputWrite`,
`oblReset`), and a slot changes only the names its processes drive (`edgesV_frame`, `settleRaw_frame`,
`commitNba2_frame`), so the committed and settled view agrees with the pre-edge view on every event source and no
follow-up event fires (`slot_noFollowup`). The step is then its first round (`step_of_onePass`, `SeqCycleStep.lean`).
This also excludes, by the same obligations, every edge produced inside one nonblocking commit or one blocking sequence
(an event source is never written at all). -/

/-- **The continuous-assign region on the clocked profile is one `settleV`**, under the topological obligation, from a
coherent state with a coherent memory; the memory is unchanged. -/
theorem CoreMemDesign.settleCanonical_seq {E : CoreMemDesign} (hP : E.SeqProfileI)
    (ht : E.topoC = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory) {v' : SvState}
    (hv : E.settleV (E.memOf st.memory) (E.scalar.view st.scalar) = .ok v') :
    ∃ st', E.settleCanonical E.env E.elems st E.processes.toList = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.Coherent st' ∧ st'.memory = st.memory := by
  obtain ⟨s1, hs1, hv1, hc1, hm1⟩ := CoreMemDesign.settleAssign_seq hP hc hmc hv
  have hidem := CoreMemDesign.settleV_idem ht (CoreMemDesign.matV_view hP.names hP.four hc.typed) hv
  obtain ⟨s2, hs2, hv2, hc2, hm2⟩ := CoreMemDesign.settleAssign_seq hP hc1 (by rw [hm1]; exact hmc)
    (by rw [hv1, hm1]; exact hidem)
  obtain ⟨s, hs, hor⟩ := CoreMemDesign.settleCanonical_of_fixpoint hs1 hs2 (by rw [hv1, hv2])
  rcases hor with rfl | rfl
  · exact ⟨_, hs, hv1, hc1, hm1⟩
  · exact ⟨_, hs, hv2, hc2, by rw [hm2, hm1]⟩

#print axioms CoreMemDesign.settleCanonical_seq

theorem CoreMemDesign.runCombSettleQuiesce_view_refines_of_each
    {E : CoreMemDesign} {limit : Nat}
    {before current : CoreMemState} {beforeView currentView : SvState}
    {procs : List CoreMemProc} {st' : CoreMemState} {v' : SvState} {mv : MemV}
    (hP : E.SeqProfileI) (htopo : E.topoC = true)
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hbeforeC : E.Coherent before) (hcurrentC : E.Coherent current)
    (hbeforeM : E.MemCoherent before.memory) (hcurrentM : E.MemCoherent current.memory)
    (hmv : mv = E.memOf current.memory)
    (hprocs : procs = E.processes.toList)
    (hmem : ∀ {before current st : CoreMemState},
      E.runComb before current procs = .ok st → st.memory = current.memory)
    (hbeforeView : beforeView = E.scalar.view before.scalar)
    (hcurrentView : currentView = E.scalar.view current.scalar)
    (hmatBefore : E.matV beforeView = beforeView)
    (hmatCurrent : E.matV currentView = currentView)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewCongr E.env body
      | .latch _ => False
      | _ => True)
    (hstate : E.runCombSettleQuiesce limit before current procs = .ok st')
    (hview : E.runCombSettleQuiesceV limit mv beforeView currentView procs = .ok v') :
    E.scalar.view st'.scalar = v' := by
  subst procs
  induction limit generalizing before current beforeView currentView st' v' with
  | zero =>
      simp [CoreMemDesign.runCombSettleQuiesce] at hstate
  | succ n ih =>
      simp only [CoreMemDesign.runCombSettleQuiesce, CoreMemDesign.runCombSettleQuiesceV]
        at hstate hview
      cases hcmb : E.runComb before current E.processes.toList with
      | timeout => simp [hcmb] at hstate
      | unsupported msg => simp [hcmb] at hstate
      | ok combed =>
          have hcombedMem : combed.memory = current.memory := hmem hcmb
          have hmvCombed : mv = E.memOf combed.memory := by
            rw [hmv, hcombedMem]
          cases hvcomb : E.runCombV beforeView currentView E.processes.toList with
          | timeout => simp [hvcomb] at hview
          | unsupported msg => simp [hvcomb] at hview
          | ok combedView =>
              have hprocC : ∀ p ∈ E.processes.toList, match p with
                  | .comb body => E.CombStmtCoherent E.env body
                  | .latch _ => False
                  | _ => True := by
                intro p hp
                cases p with
                | comb body => exact (hproc (.comb body) hp).1
                | latch body => exact hproc (.latch body) hp
                | primitive kind name width => trivial
                | assign target value => trivial
                | edge f => trivial
                | initial body => trivial
                | implicit body => trivial
                | event events body => trivial
                | unsupported kind text => trivial
              have hcomb := E.runCombQuiesce_coherent_of_each hnd h4 hcurrentC hcurrentM
                hprocC hcmb
              have hcombView := E.runCombQuiesce_view_refines_of_each
                (limit := 4096) (before := before) (current := current)
                (beforeView := beforeView) (currentView := currentView)
                hnd h4 hm0 hbeforeC hcurrentC hbeforeM hcurrentM
                hbeforeView hcurrentView hmatBefore hmatCurrent hread hproc hcmb hvcomb
              simp only [hcmb, hvcomb, Res.ok_bind] at hstate hview
              rw [hmvCombed] at hview
              cases hset : E.settleCanonical E.env E.elems combed E.processes.toList with
              | timeout => simp [hset] at hstate
              | unsupported msg => simp [hset] at hstate
              | ok settled =>
                  cases hvset : E.settleV (E.memOf combed.memory) combedView with
                  | timeout => simp [hvset] at hview
                  | unsupported msg => simp [hvset] at hview
                  | ok settledView =>
                      have hvset' := hvset
                      rw [← hcombView] at hvset'
                      obtain ⟨settled₀, hset₀, hsettledView, hsettledC, hsettledMem⟩ :=
                        E.settleCanonical_seq hP htopo hcomb.1 hcomb.2 hvset'
                      have hsettledEq : settled₀ = settled := by
                        exact Res.ok.inj (hset₀.symm.trans hset)
                      subst settled₀
                      have hmatCombed : E.matV combedView = combedView := by
                        rw [← hcombView]
                        exact E.matV_view hnd h4 hcomb.1.typed
                      have hsettledM : E.MemCoherent settled.memory := by
                        rw [hsettledMem]
                        exact hcomb.2
                      simp only [hset, hvset, Res.ok_bind] at hstate hview
                      cases heq : E.scalar.view current.scalar == E.scalar.view settled.scalar with
                      | true =>
                          have heqv : (currentView == settledView) = true := by
                            rw [beq_iff_eq, hcurrentView, ← hsettledView]
                            exact beq_iff_eq.mp heq
                          simp only [heq, heqv, ↓reduceIte, Res.ok.injEq] at hstate hview
                          obtain rfl := hstate
                          exact hsettledView.trans hview
                      | false =>
                          have heqv : (currentView == settledView) = false := by
                            apply beq_eq_false_iff_ne.mpr
                            intro hEq
                            apply beq_eq_false_iff_ne.mp heq
                            rw [← hcurrentView, hEq, ← hsettledView]
                          simp only [heq, heqv, Bool.false_eq_true, ↓reduceIte] at hstate hview
                          have hmatSettled : E.matV settledView = settledView :=
                            E.matV_settleV hnd h4 hvset
                          have hmvSettled : mv = E.memOf settled.memory := by
                            rw [hmvCombed, hsettledMem]
                          rw [← hsettledMem, ← hmvSettled] at hview
                          exact ih (before := combed) (current := settled)
                            (beforeView := combedView) (currentView := settledView)
                            (st' := st') (v' := v') (hmv := hmvSettled)
                            hcomb.1 hsettledC hcomb.2 hsettledM hcombView.symm hsettledView.symm
                            hmatCombed hmatSettled hstate hview

/-! The combined active-region runner alternates source-shaped comb execution
with the existing continuous-assignment fixpoint.  Its coherence receipt is
global in the caller's limit; settle totality is a separate premise because a
successful route run must not be confused with a proof that every settle
evaluation terminates. -/
theorem CoreMemDesign.runCombSettleQuiesce_coherent_of_each
    {E : CoreMemDesign} {limit : Nat} {before current st' : CoreMemState}
    {procs : List CoreMemProc} (hP : E.SeqProfileI) (htopo : E.topoC = true)
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hprocs : procs = E.processes.toList)
    (hc : E.Coherent current) (hm : E.MemCoherent current.memory)
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body
      | .latch _ => False
      | _ => True)
    (hsettle : ∀ {st : CoreMemState}, E.Coherent st → E.MemCoherent st.memory →
      ∃ v, E.settleV (E.memOf st.memory) (E.scalar.view st.scalar) = .ok v)
    (h : E.runCombSettleQuiesce limit before current procs = .ok st') :
    E.Coherent st' ∧ E.MemCoherent st'.memory := by
  induction limit generalizing before current st' with
  | zero =>
      simp [CoreMemDesign.runCombSettleQuiesce] at h
  | succ n ih =>
      simp only [CoreMemDesign.runCombSettleQuiesce] at h
      cases hcmb : E.runComb before current procs with
      | timeout => simp [hcmb] at h
      | unsupported msg => simp [hcmb] at h
      | ok combed =>
          have hcomb := E.runCombQuiesce_coherent_of_each hnd h4 hc hm hproc hcmb
          obtain ⟨hcc, hcm⟩ := hcomb
          obtain ⟨vsettle, hvsettle⟩ := hsettle hcc hcm
          subst procs
          have hcan := E.settleCanonical_seq hP htopo hcc hcm hvsettle
          simp only [hcmb, Res.ok_bind] at h
          cases hset : E.settleCanonical E.env E.elems combed E.processes.toList with
          | timeout => simp [hset] at h
          | unsupported msg => simp [hset] at h
          | ok settled =>
              obtain ⟨settled', hset', hv', hc', hm'⟩ := hcan
              have heq : settled' = settled := by
                exact Res.ok.inj (hset'.symm.trans hset)
              subst settled'
              simp only [hset, Res.ok_bind, Res.ok.injEq] at h
              cases heqv : E.scalar.view current.scalar == E.scalar.view settled.scalar with
              | true =>
                  simp only [heqv, ↓reduceIte, Res.ok.injEq] at h
                  obtain rfl := h
                  exact ⟨hc', by rw [hm']; exact hcm⟩
              | false =>
                  simp only [heqv, Bool.false_eq_true, ↓reduceIte] at h
                  exact ih (before := combed) (current := settled) (st' := st') hc'
                    (by rw [hm']; exact hcm) h

theorem CoreMemDesign.runCombSettleQuiesce_of_view_success_of_each
    {E : CoreMemDesign} {limit : Nat}
    {before current : CoreMemState} {beforeView currentView : SvState}
    {procs : List CoreMemProc} {v' : SvState} {mv : MemV}
    (hP : E.SeqProfileI) (htopo : E.topoC = true)
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup) (h4 : AllFour E.scalar)
    (hm0 : E.MemCoherent E.initial.memory)
    (hbeforeC : E.Coherent before) (hcurrentC : E.Coherent current)
    (hbeforeM : E.MemCoherent before.memory) (hcurrentM : E.MemCoherent current.memory)
    (hbeforeView : beforeView = E.scalar.view before.scalar)
    (hcurrentView : currentView = E.scalar.view current.scalar)
    (hmv : mv = E.memOf current.memory)
    (hprocs : procs = E.processes.toList)
    (hmem : ∀ {before current st : CoreMemState},
      E.runComb before current procs = .ok st → st.memory = current.memory)
    (hread : ∀ {b₁ b₂ c₁ c₂ : CoreMemState} {bv₁ bv₂ cv₁ cv₂ : SvState}
      {i : Nat} {body : PStmt},
      E.Coherent b₁ → E.Coherent b₂ → E.MemCoherent b₁.memory → E.MemCoherent b₂.memory →
      E.Coherent c₁ → E.Coherent c₂ → E.MemCoherent c₁.memory → E.MemCoherent c₂.memory →
      E.scalar.view b₁.scalar = E.scalar.view b₂.scalar →
      E.scalar.view c₁.scalar = E.scalar.view c₂.scalar → bv₁ = bv₂ → cv₁ = cv₂ →
      E.readChangedAt b₁ c₁ bv₁ cv₁ i (coreMemCombExternalReadExprs body) =
        E.readChangedAt b₂ c₂ bv₂ cv₂ i (coreMemCombExternalReadExprs body))
    (hproc : ∀ p ∈ procs, match p with
      | .comb body => E.CombStmtCoherent E.env body ∧ E.CombStmtViewRefines E.env body
      | .latch _ => False
      | _ => True)
    (hview : E.runCombSettleQuiesceV limit mv beforeView currentView procs = .ok v') :
    ∃ st', E.runCombSettleQuiesce limit before current procs = .ok st' ∧
      E.scalar.view st'.scalar = v' ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  subst procs
  induction limit generalizing before current beforeView currentView v' with
  | zero =>
      simp [CoreMemDesign.runCombSettleQuiesceV] at hview
  | succ n ih =>
      simp only [CoreMemDesign.runCombSettleQuiesceV, CoreMemDesign.runCombSettleQuiesce] at hview
      cases hvcomb : E.runCombV beforeView currentView E.processes.toList with
      | timeout => simp [hvcomb] at hview
      | unsupported msg => simp [hvcomb] at hview
      | ok combedView =>
          have hcombView : E.runCombQuiesceV 4096 beforeView currentView E.processes.toList =
              .ok combedView := by
            simpa [CoreMemDesign.runCombV] using hvcomb
          obtain ⟨combed, hcomb, hcombedView, hcombedC, hcombedM⟩ :=
            E.runCombQuiesce_of_view_success_of_each
              (limit := 4096) hnd h4 hm0 hbeforeC hcurrentC hbeforeM hcurrentM
              hbeforeView hcurrentView hread hproc hcombView
          have hcombedMem : combed.memory = current.memory := hmem hcomb
          have hmvCombed : mv = E.memOf combed.memory := by
            rw [hmv, hcombedMem]
          simp only [hvcomb, Res.ok_bind] at hview
          rw [hmvCombed] at hview
          cases hvset : E.settleV (E.memOf combed.memory) combedView with
          | timeout => simp [hvset] at hview
          | unsupported msg => simp [hvset] at hview
          | ok settledView =>
              have hvset' := hvset
              rw [← hcombedView] at hvset'
              obtain ⟨settled, hsettled, hsettledView, hsettledC, hsettledMem⟩ :=
                E.settleCanonical_seq hP htopo hcombedC hcombedM hvset'
              have hsettledM : E.MemCoherent settled.memory := by
                rw [hsettledMem]
                exact hcombedM
              simp only [hvset, Res.ok_bind] at hview
              cases heq : currentView == settledView with
              | true =>
                  simp only [heq, ↓reduceIte, Res.ok.injEq] at hview
                  obtain rfl := hview
                  have heq' : (E.scalar.view current.scalar == E.scalar.view settled.scalar) = true := by
                    apply beq_iff_eq.mpr
                    exact hcurrentView.symm.trans ((beq_iff_eq.mp heq).trans hsettledView.symm)
                  have hrun : E.runCombSettleQuiesce (n + 1) before current E.processes.toList =
                      .ok settled := by
                    change (do
                      let combed ← E.runComb before current E.processes.toList
                      let settled ← E.settleCanonical E.env E.elems combed E.processes.toList
                      if E.scalar.view current.scalar == E.scalar.view settled.scalar then
                        .ok settled
                      else E.runCombSettleQuiesce n combed settled E.processes.toList) = .ok settled
                    rw [CoreMemDesign.runComb, hcomb]
                    simp only [hsettled, Res.ok_bind]
                    simp [heq']
                  exact ⟨settled, hrun, hsettledView, hsettledC, hsettledM⟩
              | false =>
                  simp only [heq, Bool.false_eq_true, ↓reduceIte] at hview
                  have hsettledView' : settledView = E.scalar.view settled.scalar := hsettledView.symm
                  have hmvSettled : mv = E.memOf settled.memory := by
                    rw [hmvCombed, hsettledMem]
                  have hview' : E.runCombSettleQuiesceV n mv combedView settledView
                      E.processes.toList = .ok v' := by
                    simpa [hmvSettled, hsettledMem] using hview
                  obtain ⟨tail, htail, htailView, htailC, htailM⟩ :=
                    ih (before := combed) (current := settled)
                      (beforeView := combedView) (currentView := settledView)
                      (v' := v') hcombedC hsettledC hcombedM hsettledM
                      hcombedView.symm hsettledView' hmvSettled hview'
                  have hrun : E.runCombSettleQuiesce (n + 1) before current E.processes.toList =
                      .ok tail := by
                    change (do
                      let combed ← E.runComb before current E.processes.toList
                      let settled ← E.settleCanonical E.env E.elems combed E.processes.toList
                      if E.scalar.view current.scalar == E.scalar.view settled.scalar then
                        .ok settled
                      else E.runCombSettleQuiesce n combed settled E.processes.toList) = .ok tail
                    rw [CoreMemDesign.runComb, hcomb]
                    simp only [hsettled, Res.ok_bind]
                    have hne : E.scalar.view current.scalar ≠ E.scalar.view settled.scalar := by
                      intro hs
                      apply beq_eq_false_iff_ne.mp heq
                      exact hcurrentView.trans (hs.trans hsettledView'.symm)
                    simp [hne, htail]
                  exact ⟨tail, hrun, htailView, htailC, htailM⟩

/-! ### The frame: a slot changes only the names its processes drive -/

/-- A write-target leaf whose name is in `S` (not a concatenation). -/
abbrev seqLeafIn (S : List String) (l : Lhs2) : Prop := (∀ ps, l ≠ .concat ps) ∧ l.name ∈ S

/-- A write target whose leaves are `seqLeafIn S`: a leaf, or a concatenation of leaves. -/
abbrev seqLhsIn (S : List String) (l : Lhs2) : Prop :=
  seqLeafIn S l ∨ ∃ ps, l = .concat ps ∧ ∀ x ∈ ps, seqLeafIn S x

private theorem seq_except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp [bind, Except.bind])
  | ok a => exact ⟨a, rfl, h⟩

private theorem seq_mapM_ok_mem {ε α β : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h, y, hy => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; simp at hy
  | x :: xs, ys, h, y, hy => by
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := seq_except_bind_ok h
      obtain ⟨bs, hbs, h⟩ := seq_except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨x, by simp, hb⟩
      · obtain ⟨x', hx', hfx⟩ := seq_mapM_ok_mem hbs y hy
        exact ⟨x', by simp [hx'], hfx⟩

private theorem seq_baseNames_mem_list : ∀ {parts : List PLhs} {p : PLhs}, p ∈ parts →
    ∀ x ∈ PLhs.baseNames p, x ∈ PLhs.baseNamesList parts
  | [], _, h, _, _ => by simp at h
  | q :: qs, p, h, x, hx => by
      simp only [List.mem_cons] at h
      simp only [PLhs.baseNamesList, List.mem_append]
      rcases h with rfl | h
      · exact Or.inl hx
      · exact Or.inr (seq_baseNames_mem_list h x hx)

/-- A leaf the target compiler lowers writes the target's own base name. -/
theorem seq_instLhsLeaf2_in {env : IEnv} {elems : List (String × Nat)} (t : PLhs) {l : Lhs2} {w : Nat}
    (h : instLhsLeaf2 env elems t = .ok (l, w)) : seqLeafIn (PLhs.baseNames t) l := by
  cases t <;> simp only [instLhsLeaf2, arrayElemTarget, arrayPartTarget] at h <;> (repeat' split at h) <;>
    first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -⟩ := h
       exact ⟨fun ps => by simp, by simp [Lhs2.name, PLhs.baseNames]⟩)

/-- **The target compiler keeps the base names**: every leaf of a compiled target writes a base name of the source
target. -/
theorem seq_instLhs2_in {env : IEnv} {elems : List (String × Nat)} (t : PLhs) {l : Lhs2} {w : Nat}
    (h : instLhs2 env elems t = .ok (l, w)) : seqLhsIn (PLhs.baseNames t) l := by
  cases t with
  | concat parts =>
      right
      simp only [instLhs2] at h
      split at h
      · obtain ⟨_, he, -⟩ := seq_except_bind_ok h
        cases he
      obtain ⟨lowered, hlow, h⟩ := seq_except_bind_ok h
      split at h
      · obtain ⟨_, he, -⟩ := seq_except_bind_ok h
        cases he
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨_, rfl, fun x hx => ?_⟩
      obtain ⟨⟨y, wy⟩, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p, hp, hpy⟩ := seq_mapM_ok_mem hlow _ hy
      obtain ⟨hc, hn⟩ := seq_instLhsLeaf2_in p hpy
      exact ⟨hc, seq_baseNames_mem_list hp _ hn⟩
  | ident n => exact Or.inl (seq_instLhsLeaf2_in _ (by simpa [instLhs2] using h))
  | bitSel n i => exact Or.inl (seq_instLhsLeaf2_in _ (by simpa [instLhs2] using h))
  | partSel n a b => exact Or.inl (seq_instLhsLeaf2_in _ (by simpa [instLhs2] using h))
  | arrayElem n is => exact Or.inl (seq_instLhsLeaf2_in _ (by simpa [instLhs2] using h))
  | arrayPart n is m a b => exact Or.inl (seq_instLhsLeaf2_in _ (by simpa [instLhs2] using h))
  | aggregateMember base path =>
      exact False.elim (by simpa [instLhs2, instLhsLeaf2] using h)
  | arrayBitSel n is bit =>
      exact False.elim (by simpa [instLhs2, instLhsLeaf2] using h)

/-- A leaf resolves to its own name. -/
theorem seq_resolveLhs2_name {fuel : Nat} {v : SvState} {l : Lhs2} (hl : ∀ ps, l ≠ .concat ps) {n : String}
    {w : Option (Nat × Nat)} (h : resolveLhs2 fuel v l = .ok (n, w)) : n = l.name := by
  cases l with
  | ident m =>
      simp only [resolveLhs2] at h
      cases hm : SvState.lookup v m with
      | none => rw [hm] at h; simp at h
      | some old =>
          rw [hm] at h
          simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
          exact h.1.symm
  | slice m lo w' =>
      simp only [resolveLhs2, Res.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm
  | index m idx ew =>
      simp only [resolveLhs2] at h
      obtain ⟨iv, -, h⟩ := Res.bind_eq_ok.mp h
      (repeat' split at h) <;> simp_all [Lhs2.name]
  | concat ps => exact absurd rfl (hl ps)

private theorem seq_foldlM_wins {g : Lhs2 → Res (List (String × Nat × Nat))} :
    ∀ (l : List Lhs2) (acc ws : List (String × Nat × Nat)),
      l.foldlM (fun acc part => do let w ← g part; pure (acc ++ w)) acc = .ok ws →
      ∀ x ∈ ws, x ∈ acc ∨ ∃ p ∈ l, ∃ w, g p = .ok w ∧ x ∈ w
  | [], acc, ws, h => by
      simp only [List.foldlM] at h
      cases h
      exact fun x hx => Or.inl hx
  | p :: ps, acc, ws, h => by
      simp only [List.foldlM] at h
      cases hg : g p with
      | ok w =>
        rw [hg] at h
        simp only [Res.ok_bind, Res.pure_eq] at h
        intro x hx
        rcases seq_foldlM_wins ps (acc ++ w) ws h x hx with h1 | ⟨q, hq, w', hw', hx'⟩
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨p, List.mem_cons_self .., w, hg, h1⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, w', hw', hx'⟩
      | timeout => rw [hg] at h; simp at h
      | unsupported m => rw [hg] at h; simp at h

/-- A leaf's windows are its own. -/
theorem seq_resolveConcatLhs2_leaf {fuel : Nat} {v : SvState} {l : Lhs2} (hl : ∀ ps, l ≠ .concat ps)
    {ws : List (String × Nat × Nat)} (h : resolveConcatLhs2 fuel v l = .ok ws) : ∀ u ∈ ws, u.1 = l.name := by
  have key : ∀ (name : String) (win : Option (Nat × Nat)), resolveLhs2 fuel v l = .ok (name, win) →
      (match win with
        | some (lo, width) => (pure [(name, lo, width)] : Res (List (String × Nat × Nat)))
        | none => .unsupported "continuous concatenation target has no fixed window") = .ok ws →
      ∀ u ∈ ws, u.1 = l.name := by
    intro name win hres hw u hu
    have hn := seq_resolveLhs2_name hl hres
    cases win with
    | none => simp at hw
    | some lw =>
        obtain ⟨lo, width⟩ := lw
        simp only [Res.pure_eq, Res.ok.injEq] at hw
        subst hw
        simp only [List.mem_singleton] at hu
        subst hu
        exact hn
  cases l with
  | ident m =>
      simp only [resolveConcatLhs2] at h
      obtain ⟨⟨name, win⟩, hres, h⟩ := Res.bind_eq_ok.mp h
      exact key name win hres h
  | slice m lo w =>
      simp only [resolveConcatLhs2] at h
      obtain ⟨⟨name, win⟩, hres, h⟩ := Res.bind_eq_ok.mp h
      exact key name win hres h
  | index m idx ew =>
      simp only [resolveConcatLhs2] at h
      obtain ⟨⟨name, win⟩, hres, h⟩ := Res.bind_eq_ok.mp h
      exact key name win hres h
  | concat ps => exact absurd rfl (hl ps)

/-- **The window resolver keeps the names**: every window of a target whose leaves write names in `S` is in `S`. -/
theorem seq_resolveConcatLhs2_in {fuel : Nat} {v : SvState} {S : List String} {l : Lhs2} (hl : seqLhsIn S l)
    {ws : List (String × Nat × Nat)} (h : resolveConcatLhs2 fuel v l = .ok ws) : ∀ u ∈ ws, u.1 ∈ S := by
  rcases hl with ⟨hc, hn⟩ | ⟨ps, rfl, hps⟩
  · intro u hu
    rw [seq_resolveConcatLhs2_leaf hc h u hu]
    exact hn
  · rw [resolveConcatLhs2.eq_1] at h
    intro u hu
    rcases seq_foldlM_wins ps [] ws h u hu with h1 | ⟨p, hp, w, hw, hu'⟩
    · simp at h1
    · obtain ⟨hpc, hpn⟩ := hps p hp
      rw [seq_resolveConcatLhs2_leaf hpc hw u hu']
      exact hpn

private theorem seq_writeConcat_go_frame (rep : LVec) : ∀ (ws : List (String × Nat × Nat)) (st st' : SvState)
    (rw : Nat), writeConcatLhs2.go rep st ws rw = .ok st' →
      ∀ x, x ∉ ws.map Prod.fst → SvState.lookup st' x = SvState.lookup st x
  | [], st, st', rw, h, x, _ => by
      simp only [writeConcatLhs2.go, Res.ok.injEq] at h
      subst h; rfl
  | (n, lo, w) :: rest, st, st', rw, h, x, hx => by
      simp only [writeConcatLhs2.go] at h
      have hxn : n ≠ x := fun h' => hx (by simp [h'])
      have hxr : x ∉ rest.map Prod.fst := fun h' => hx (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h')
      cases hs : SvState.lookup st n with
      | none => rw [hs] at h; simp at h
      | some old =>
          rw [hs] at h
          simp only at h
          rw [seq_writeConcat_go_frame rep rest _ st' _ h x hxr, lookup_set']
          simp [hxn]

/-- The concatenation writer changes only its windows' names. -/
theorem seq_writeConcatLhs2_frame {st st' : SvState} {value : LVec} {ws : List (String × Nat × Nat)}
    (h : writeConcatLhs2 st value ws = .ok st') : ∀ x, x ∉ ws.map Prod.fst → SvState.lookup st' x = SvState.lookup st x :=
  seq_writeConcat_go_frame _ ws st st' _ h

private theorem seq_scalarNbaWindows_go_names (rep : LVec) : ∀ (ws : List (String × Nat × Nat)) (rw : Nat),
    ∀ u ∈ scalarNbaWindows.go rep ws rw, u.1 ∈ ws.map Prod.fst
  | [], _, u, hu => by simp [scalarNbaWindows.go] at hu
  | (n, lo, w) :: rest, rw, u, hu => by
      simp only [scalarNbaWindows.go, List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp
      · exact List.mem_cons_of_mem _ (seq_scalarNbaWindows_go_names rep rest _ u hu)

/-- The nonblocking updates of a select or concatenation target name its windows. -/
theorem seq_scalarNbaWindows_names (x : LVec) (ws : List (String × Nat × Nat)) :
    ∀ u ∈ scalarNbaWindows x ws, u.1 ∈ ws.map Prod.fst :=
  seq_scalarNbaWindows_go_names _ ws _

/-- The commit of a queue changes only the names it updates. -/
theorem commitNba2_frame (q : NbaQueue2) (st : SvState) (x : String) (h : ∀ u ∈ q, u.1 ≠ x) :
    SvState.lookup (commitNba2 st q) x = SvState.lookup st x := by
  unfold commitNba2
  induction q generalizing st with
  | nil => rfl
  | cons u q ih =>
      rw [List.foldl_cons, ih _ (fun u' hu' => h u' (List.mem_cons_of_mem _ hu'))]
      have hu : u.1 ≠ x := h u (by simp)
      split
      · rw [lookup_set']; simp [hu]
      · rfl

/-- `setV` changes only its name. -/
theorem CoreMemDesign.lookup_setV_ne {E : CoreMemDesign} {v : SvState} {n x : String} (h : n ≠ x) (y : LVec) :
    SvState.lookup (E.setV v n y) x = SvState.lookup v x := by
  unfold CoreMemDesign.setV
  split
  · split
    · rw [lookup_set']; simp [h]
    · rfl
  · rfl

/-- The materialization is idempotent (on distinct 4-state declarations). -/
theorem CoreMemDesign.matV_matV {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) (r : SvState) : E.matV (E.matV r) = E.matV r := by
  rw [← E.view_storeFromView r]
  exact CoreMemDesign.matV_view hnd h4 (E.typed_storeFromView r)

/-- An edge-body result that changes no name outside `S` (on the materialized view) and issues updates of names in `S`
only. -/
def CoreMemDesign.FrameV (E : CoreMemDesign) (S : List String) (v : SvState) (r : ExecV) : Prop :=
  (∀ x, x ∉ S → SvState.lookup (E.matV r.1) x = SvState.lookup (E.matV v) x) ∧ ∀ u ∈ r.2.1, u.1 ∈ S

theorem CoreMemDesign.FrameV.mono {E : CoreMemDesign} {S S' : List String} {v : SvState} {r : ExecV}
    (h : E.FrameV S v r) (hS : ∀ x ∈ S, x ∈ S') : E.FrameV S' v r :=
  ⟨fun x hx => h.1 x fun h' => hx (hS x h'), fun u hu => hS _ (h.2 u hu)⟩

/-- A select or concatenation write on a view changes only its target's names. -/
theorem CoreMemDesign.writeLhsV_frame {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) {S : List String} {v v' : SvState} {l : Lhs2} {value : LVec} (hl : seqLhsIn S l)
    (h : E.writeLhsV v l value = .ok v') : ∀ x, x ∉ S → SvState.lookup (E.matV v') x = SvState.lookup (E.matV v) x := by
  intro x hx
  cases l with
  | concat ps =>
      simp only [CoreMemDesign.writeLhsV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨ws, hws, v'', hw, rfl⟩ := h
      rw [CoreMemDesign.matV_matV hnd h4]
      apply CoreMemDesign.lookup_matV_congr
      apply seq_writeConcatLhs2_frame hw x
      intro hxm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxm
      exact hx (seq_resolveConcatLhs2_in hl hws u hu)
  | _ =>
      have hleaf : ∀ {l' : Lhs2}, seqLhsIn S l' → (∀ ps, l' ≠ .concat ps) → seqLeafIn S l' := by
        intro l' h1 h2
        rcases h1 with h1 | ⟨ps, rfl, -⟩
        · exact h1
        · exact absurd rfl (h2 ps)
      simp only [CoreMemDesign.writeLhsV, Res.bind_eq_ok] at h
      obtain ⟨⟨name, win⟩, hres, h⟩ := h
      have hlf := hleaf hl (fun ps => by simp)
      have hname : name ∈ S := by rw [seq_resolveLhs2_name hlf.1 hres]; exact hlf.2
      have hnx : name ≠ x := fun h' => hx (h' ▸ hname)
      dsimp only at h
      (repeat' split at h) <;> simp only [Res.ok.injEq, reduceCtorEq] at h <;> (try subst h) <;>
        (try rfl) <;> exact CoreMemDesign.lookup_matV_congr (CoreMemDesign.lookup_setV_ne hnx _)

/-- The route's select-target compiler is the target compiler. -/
theorem CoreMemDesign.scalarLhs2_ok {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)} {t : PLhs}
    {l : Lhs2} {w : Nat} (h : E.scalarLhs2 env elems t = .ok (l, w)) : instLhs2 env elems t = .ok (l, w) := by
  unfold CoreMemDesign.scalarLhs2 at h
  cases hi : instLhs2 env elems t with
  | ok res => rw [hi] at h; simp only [Res.ok.injEq] at h; rw [h]
  | error e => rw [hi] at h; simp at h

/-- The nonblocking updates of a compiled select or concatenation target name the target's base names. -/
theorem CoreMemDesign.nbaWindows_in {E : CoreMemDesign} {env : IEnv} {t : PLhs} {l : Lhs2} {w : Nat}
    (hl : E.scalarLhs2 env E.elems t = .ok (l, w)) {v : SvState} {ws : List (String × Nat × Nat)}
    (hws : resolveConcatLhs2 4096 v l = .ok ws) (x : LVec) : ∀ u ∈ scalarNbaWindows x ws, u.1 ∈ PLhs.baseNames t := by
  intro u hu
  obtain ⟨u', hu', he⟩ := List.mem_map.mp (seq_scalarNbaWindows_names x ws u hu)
  rw [← he]
  exact seq_resolveConcatLhs2_in (seq_instLhs2_in t (CoreMemDesign.scalarLhs2_ok hl)) hws u' hu'

/-- The frame of the loop fold, from the frame of its body's runs. -/
theorem CoreMemDesign.execLoopV_frame {E : CoreMemDesign} {S : List String} {v : SvState} {step : Int → Res ExecV}
    (hstep : ∀ i r, step i = .ok r → E.FrameV S v r) :
    ∀ (values : List Int) (r : ExecV), execLoopV v step values = .ok r → E.FrameV S v r
  | [], r, h => by
      simp only [execLoopV, Res.ok.injEq] at h
      subst h
      exact ⟨fun _ _ => rfl, by simp⟩
  | i :: rest, r, h => by
      simp only [execLoopV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨a, h1, b, h2, rfl⟩ := h
      have ha := hstep i a h1
      have hb := CoreMemDesign.execLoopV_frame hstep rest b h2
      refine ⟨fun _ _ => rfl, fun u hu => ?_⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact ha.2 u hu
      · exact hb.2 u hu

mutual

/-- **The frame of an edge body**: the view changes, on the materialized view, only at the names the body writes, and
the nonblocking updates name them. -/
theorem CoreMemDesign.execV_frame {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (b : PStmt) (r : ExecV), E.execV env v mv b = .ok r → E.FrameV b.writes v r
  | .nbaAssign t e, r, h => by
      simp only [CoreMemDesign.execV] at h
      split at h
      · simp at h
      · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
        obtain ⟨x, -, rfl⟩ := h
        exact ⟨fun _ _ => rfl, by simp [PStmt.writes]⟩
  | .nbaAssignL lhs e, r, h => by
      cases lhs with
      | ident t =>
          simp only [CoreMemDesign.execV] at h
          split at h
          · simp at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
            obtain ⟨x, -, rfl⟩ := h
            exact ⟨fun _ _ => rfl, by simp [PStmt.writes, PLhs.baseNames]⟩
      | arrayElem name indices =>
          simp only [CoreMemDesign.execV] at h
          split at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
            obtain ⟨⟨l, w⟩, hl, x, -, ws, hws, rfl⟩ := h
            exact ⟨fun _ _ => rfl, CoreMemDesign.nbaWindows_in hl hws x⟩
          · split at h
            · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
              obtain ⟨x, -, iv, -, rfl⟩ := h
              exact ⟨fun _ _ => rfl, by simp⟩
            · simp at h
      | _ =>
          simp only [CoreMemDesign.execV, Res.bind_eq_ok, Res.ok.injEq] at h
          obtain ⟨⟨l, w⟩, hl, x, -, ws, hws, rfl⟩ := h
          exact ⟨fun _ _ => rfl, CoreMemDesign.nbaWindows_in hl hws x⟩
  | .blockingAssign n e, r, h => by
      simp only [CoreMemDesign.execV] at h
      split at h
      · simp at h
      · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
        obtain ⟨x, -, rfl⟩ := h
        refine ⟨fun y hy => CoreMemDesign.lookup_matV_congr (CoreMemDesign.lookup_setV_ne ?_ _), by simp⟩
        intro h'; subst h'; simp [PStmt.writes] at hy
  | .blockingAssignL lhs e, r, h => by
      cases lhs with
      | ident n =>
          simp only [CoreMemDesign.execV] at h
          split at h
          · simp at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
            obtain ⟨x, -, rfl⟩ := h
            refine ⟨fun y hy => CoreMemDesign.lookup_matV_congr (CoreMemDesign.lookup_setV_ne ?_ _), by simp⟩
            intro h'; subst h'; simp [PStmt.writes, PLhs.baseNames] at hy
      | arrayElem name indices =>
          simp only [CoreMemDesign.execV] at h
          split at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
            obtain ⟨⟨l, w⟩, hl, x, -, v', hw, rfl⟩ := h
            exact ⟨CoreMemDesign.writeLhsV_frame hnd h4 (seq_instLhs2_in _ (CoreMemDesign.scalarLhs2_ok hl)) hw,
              by simp⟩
          · simp at h
      | _ =>
          simp only [CoreMemDesign.execV, Res.bind_eq_ok, Res.ok.injEq] at h
          obtain ⟨⟨l, w⟩, hl, x, -, v', hw, rfl⟩ := h
          exact ⟨CoreMemDesign.writeLhsV_frame hnd h4 (seq_instLhs2_in _ (CoreMemDesign.scalarLhs2_ok hl)) hw, by simp⟩
  | .ifStmt c y n, r, h => by
      simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
      obtain ⟨cv, -, h⟩ := h
      split at h
      · exact (CoreMemDesign.execV_frame hnd h4 env v mv y r h).mono fun x hx => by
          simp only [PStmt.writes, List.mem_append]; exact Or.inl hx
      · cases n with
        | none =>
            simp only [CoreMemDesign.execOptV, Res.ok.injEq] at h
            subst h
            exact ⟨fun _ _ => rfl, by simp⟩
        | some s =>
            simp only [CoreMemDesign.execOptV] at h
            exact (CoreMemDesign.execV_frame hnd h4 env v mv s r h).mono fun x hx => by
              simp only [PStmt.writes, PStmt.optWrites, List.mem_append]; exact Or.inr hx
  | .block body, r, h => by
      simp only [CoreMemDesign.execV] at h
      exact (CoreMemDesign.execListV_frame hnd h4 env v mv body r h).mono fun x hx => by simpa [PStmt.writes] using hx
  | .caseStmt subject items d mode check, r, h => by
      have hdflt : ∀ r', E.execOptV env v mv d = .ok r' → E.FrameV (PStmt.optWrites d) v r' := by
        intro r' hr
        cases d with
        | none =>
            simp only [CoreMemDesign.execOptV, Res.ok.injEq] at hr
            subst hr
            exact ⟨fun _ _ => rfl, by simp⟩
        | some s =>
            simp only [CoreMemDesign.execOptV] at hr
            exact (CoreMemDesign.execV_frame hnd h4 env v mv s r' hr).mono fun x hx => by simpa [PStmt.optWrites] using hx
      have hitems : ∀ sv res, E.execItemsV env v mv sv mode items (E.execOptV env v mv d) = .ok res →
          E.FrameV (PStmt.caseStmt subject items d mode check).writes v res := by
        intro sv res hres
        exact (CoreMemDesign.execItemsV_frame hnd h4 env v mv sv mode items _ res hdflt hres).mono fun x hx => by
          simpa [PStmt.writes] using hx
      simp only [CoreMemDesign.execV, Res.bind_eq_ok] at h
      obtain ⟨sv, -, h⟩ := h
      cases check
      case none => exact hitems sv r h
      all_goals
        simp only [Res.bind_eq_ok] at h
        obtain ⟨n, -, h⟩ := h
        split at h
        · exact hitems sv r h
        · simp at h
  | .forLoop it init cond step body, r, h => by
      simp only [CoreMemDesign.execV] at h
      by_cases hlb : PStmt.loopBodyB body = true
      · simp only [hlb, ↓reduceIte] at h
        cases hvals : forValues2 env it init cond step with
        | timeout => simp [hvals] at h
        | unsupported e => simp [hvals] at h
        | ok values =>
            simp only [hvals] at h
            exact (CoreMemDesign.execLoopV_frame
              (fun i r' hr => CoreMemDesign.execV_frame hnd h4 (env.bindVal it i) v mv body r' hr) values r h).mono
              fun x hx => by simp only [PStmt.writes]; exact hx
      · simp [hlb] at h
  | .unsupported .., r, h => by simp [CoreMemDesign.execV] at h

/-- The list form of `execV_frame`. -/
theorem CoreMemDesign.execListV_frame {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) (env : IEnv) (v : SvState) (mv : MemV) :
    ∀ (bs : List PStmt) (r : ExecV), E.execListV env v mv bs = .ok r → E.FrameV (PStmt.listWrites bs) v r
  | [], r, h => by
      simp only [CoreMemDesign.execListV, Res.ok.injEq] at h
      subst h
      exact ⟨fun _ _ => rfl, by simp⟩
  | s :: ss, r, h => by
      simp only [CoreMemDesign.execListV, Res.bind_eq_ok, Res.ok.injEq] at h
      obtain ⟨a, h1, b, h2, rfl⟩ := h
      have ha := CoreMemDesign.execV_frame hnd h4 env v mv s a h1
      have hb := CoreMemDesign.execListV_frame hnd h4 env a.1 mv ss b h2
      refine ⟨fun x hx => ?_, fun u hu => ?_⟩
      · simp only [PStmt.listWrites, List.mem_append, not_or] at hx
        show SvState.lookup (E.matV b.1) x = _
        rw [hb.1 x hx.2, ha.1 x hx.1]
      · simp only [PStmt.listWrites, List.mem_append]
        rcases List.mem_append.mp hu with hu | hu
        · exact Or.inl (ha.2 u hu)
        · exact Or.inr (hb.2 u hu)

/-- The arms of a `case`: the frame of the arm that runs, or of the default. -/
theorem CoreMemDesign.execItemsV_frame {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) (env : IEnv) (v : SvState) (mv : MemV) (sv : LVec) (mode : CaseMode) :
    ∀ (items : List (List PExpr × PStmt)) (dflt : Res ExecV) (res : ExecV)
      {D : List String}, (∀ r, dflt = .ok r → E.FrameV D v r) →
      E.execItemsV env v mv sv mode items dflt = .ok res → E.FrameV (PStmt.itemsWrites items ++ D) v res
  | [], dflt, res, D, hd, h => by
      simp only [CoreMemDesign.execItemsV] at h
      exact (hd res h).mono fun x hx => by simp [PStmt.itemsWrites, hx]
  | (ps, b) :: rest, dflt, res, D, hd, h => by
      simp only [CoreMemDesign.execItemsV, Res.bind_eq_ok] at h
      obtain ⟨vals, -, h⟩ := h
      split at h
      · exact (CoreMemDesign.execV_frame hnd h4 env v mv b res h).mono fun x hx => by
          simp only [PStmt.itemsWrites, List.mem_append]; exact Or.inl (Or.inl hx)
      · exact (CoreMemDesign.execItemsV_frame hnd h4 env v mv sv mode rest dflt res hd h).mono fun x hx => by
          simp only [PStmt.itemsWrites, List.mem_append] at hx ⊢
          rcases hx with h' | h'
          · exact Or.inl (Or.inr h')
          · exact Or.inr h'

end

/-- **The frame of the edge pass**: the threaded view changes, on the materialized view, only at the names the
processes drive, and the nonblocking updates name them. -/
theorem CoreMemDesign.edgesV_frame {E : CoreMemDesign} (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (h4 : AllFour E.scalar) {before after : SvState} :
    ∀ (ps : List CoreMemProc) (v : SvState) (mv : MemV) (r : ExecV), E.edgesV before after v mv ps = .ok r →
      E.FrameV (ps.flatMap CoreMemProc.targets) v r
  | [], v, mv, r, h => by
      simp only [CoreMemDesign.edgesV, Res.ok.injEq] at h
      subst h
      exact ⟨fun _ _ => rfl, by simp⟩
  | p :: rest, v, mv, r, h => by
      have hmono : ∀ x ∈ rest.flatMap CoreMemProc.targets, x ∈ (p :: rest).flatMap CoreMemProc.targets :=
        fun x hx => by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hx
      cases hpe : p.edge? with
      | none =>
          rw [CoreMemDesign.edgesV_cons_none hpe] at h
          exact (CoreMemDesign.edgesV_frame hnd h4 rest v mv r h).mono hmono
      | some f =>
          rw [CoreMemDesign.edgesV_cons_some hpe] at h
          split at h
          · simp only [Res.bind_eq_ok, Res.ok.injEq] at h
            obtain ⟨a, h1, b, h2, rfl⟩ := h
            have ha := CoreMemDesign.execV_frame hnd h4 E.env v mv f.body a h1
            have hb := CoreMemDesign.edgesV_frame hnd h4 rest a.1 mv b h2
            have hfa : ∀ x ∈ f.body.writes, x ∈ (p :: rest).flatMap CoreMemProc.targets :=
              fun x hx => by
                simp only [List.flatMap_cons, List.mem_append, CoreMemProc.targets_of_edge? hpe, List.mem_eraseDups]
                exact Or.inl hx
            refine ⟨fun x hx => ?_, fun u hu => ?_⟩
            · show SvState.lookup (E.matV b.1) x = _
              rw [hb.1 x fun h' => hx (hmono x h'), ha.1 x fun h' => hx (hfa x h')]
            · rcases List.mem_append.mp hu with hu | hu
              · exact hfa _ (ha.2 u hu)
              · exact hmono _ (hb.2 u hu)
          · exact (CoreMemDesign.edgesV_frame hnd h4 rest v mv r h).mono hmono

/-- The continuous assigns' targets are driven names. -/
theorem CoreMemDesign.assignTargets_driven {E : CoreMemDesign} :
    ∀ x ∈ assignTargets E.processes.toList, x ∈ E.driven := by
  intro x hx
  simp only [assignTargets, List.mem_flatMap] at hx
  obtain ⟨p, hp, hx⟩ := hx
  simp only [CoreMemDesign.driven, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  cases p with
  | assign t e =>
      cases t with
      | ident n => simpa [CoreMemProc.targets] using hx
      | _ => simp at hx
  | _ => simp at hx

/-- An edge's event does not occur between two views that agree on its clock and its reset (§9.4.2: an edge is a
change). -/
theorem CoreMemEdge.fires_of_agree {f : CoreMemEdge} {a b : SvState}
    (hc : SvState.lookup a f.clock = SvState.lookup b f.clock)
    (hr : ∀ r, f.reset = some r → SvState.lookup a r = SvState.lookup b r) : f.fires a b = false := by
  have hpos : ∀ x : Logic, isPosedge x x = false := by intro x; cases x <;> rfl
  have hneg : ∀ x : Logic, isNegedge x x = false := by intro x; cases x <;> rfl
  have hbc : SvState.bit0 a f.clock = SvState.bit0 b f.clock := by simp only [SvState.bit0, hc]
  unfold CoreMemEdge.fires
  rw [hbc]
  cases hrs : f.reset with
  | none => cases f.edge <;> simp [hpos, hneg]
  | some r =>
      have hbr : SvState.bit0 a r = SvState.bit0 b r := by simp only [SvState.bit0, hr r hrs]
      simp only [hbr]
      cases f.edge <;> cases f.resetHigh <;> simp [hpos, hneg]

/-- **The frame of a slot's edge round**: the view the round leaves (edges, commit, the region settled twice) agrees with
the pre-edge view on every name no process drives. -/
theorem CoreMemDesign.round_frame {E : CoreMemDesign} (hP : E.SeqProfileI) {v p s1 s2 : SvState} {mv mv' : MemV}
    {r : ExecV} (hp : E.matV p = p) (hr : E.edgesV v p p mv E.processes.toList = .ok r)
    (h1 : E.settleV mv' (commitNba2 r.1 r.2.1) = .ok s1) (h2 : E.settleV mv' s1 = .ok s2) :
    ∀ x, x ∉ E.driven → SvState.lookup s2 x = SvState.lookup p x := by
  have hfr := CoreMemDesign.edgesV_frame hP.names hP.four E.processes.toList p mv r hr
  intro x hx
  have hxa : x ∉ assignTargets E.processes.toList := fun h' => hx (CoreMemDesign.assignTargets_driven x h')
  simp only [CoreMemDesign.settleV, Res.bind_eq_ok, Res.ok.injEq] at h1 h2
  obtain ⟨raw1, hr1, rfl⟩ := h1
  obtain ⟨raw2, hr2, rfl⟩ := h2
  have e2 := CoreMemDesign.settleRaw_frame _ _ _ _ hr2 x hxa
  have e1 := CoreMemDesign.settleRaw_frame _ _ _ _ hr1 x hxa
  have ec : SvState.lookup (commitNba2 r.1 r.2.1) x = SvState.lookup r.1 x :=
    commitNba2_frame r.2.1 r.1 x fun u hu he => hx (he ▸ hfr.2 u hu)
  calc SvState.lookup (E.matV raw2) x = SvState.lookup (E.matV (E.matV raw1)) x :=
        CoreMemDesign.lookup_matV_congr e2
    _ = SvState.lookup (E.matV raw1) x := by rw [CoreMemDesign.matV_matV hP.names hP.four]
    _ = SvState.lookup (E.matV (commitNba2 r.1 r.2.1)) x := CoreMemDesign.lookup_matV_congr e1
    _ = SvState.lookup (E.matV r.1) x := CoreMemDesign.lookup_matV_congr ec
    _ = SvState.lookup (E.matV p) x := hfr.1 x hx
    _ = SvState.lookup p x := by rw [hp]

/-- **NO FOLLOW-UP EVENT**: under the obligations, the view a slot's first round leaves agrees with its pre-edge view
on every name no process drives, so no edge process's event occurs between them (no process drives an event source:
every clock and every reset is an undriven input port). The route's in-slot iteration therefore stops after the first
round. -/
theorem CoreMemDesign.slot_noFollowup {E : CoreMemDesign} (hP : E.SeqProfileI)
    (hO : E.seqOblI = true) {v p s1 s2 : SvState} {mv mv' : MemV} {r : ExecV} (hp : E.matV p = p)
    (hr : E.edgesV v p p mv E.processes.toList = .ok r)
    (h1 : E.settleV mv' (commitNba2 r.1 r.2.1) = .ok s1) (h2 : E.settleV mv' s1 = .ok s2) :
    E.firesAny p s2 = false := by
  -- the slot changes only driven names
  have hfix := CoreMemDesign.round_frame hP hp hr h1 h2
  simp only [CoreMemDesign.firesAny, List.any_eq_false]
  intro q hq
  cases q with
  | edge f =>
      have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven hO (CoreMemDesign.clock_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq))
      have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
        CoreMemDesign.source_undriven hO (CoreMemDesign.reset_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq) hr')
      simp only [CoreMemProc.firesIn, Bool.not_eq_true]
      exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' => (hfix r (hres r hr')).symm
  | event events body =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      rw [Array.getElem?_toList] at hi
      have hproc := hP.procs i (.event events body) hi
      cases hfe : coreMemEventEdge? events body with
      | none =>
          rw [CoreMemDesign.ProcOkI, hfe] at hproc
          exact False.elim hproc
      | some f =>
          have hf : f ∈ E.edgeProcs := CoreMemDesign.mem_edgeProcs.mpr
            ⟨.event events body, hq, hfe⟩
          have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven hO
            (CoreMemDesign.clock_mem_sources hf)
          have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
            CoreMemDesign.source_undriven hO (CoreMemDesign.reset_mem_sources hf hr')
          have heq := coreMemEventEdge?_spec hfe p s2
          simp only [CoreMemProc.firesIn, Bool.not_eq_true] at heq ⊢
          rw [heq.1]
          exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' =>
            (hfix r (hres r hr')).symm
  | _ => simp [CoreMemProc.firesIn]

#print axioms CoreMemDesign.slot_noFollowup

theorem CoreMemDesign.slot_noFollowup_seqOblIM {E : CoreMemDesign} (hP : E.SeqProfileI)
    (hO : E.seqOblIM = true) {v p s1 s2 : SvState} {mv mv' : MemV} {r : ExecV} (hp : E.matV p = p)
    (hr : E.edgesV v p p mv E.processes.toList = .ok r)
    (h1 : E.settleV mv' (commitNba2 r.1 r.2.1) = .ok s1) (h2 : E.settleV mv' s1 = .ok s2) :
    E.firesAny p s2 = false := by
  -- the slot changes only driven names
  have hfix := CoreMemDesign.round_frame hP hp hr h1 h2
  simp only [CoreMemDesign.firesAny, List.any_eq_false]
  intro q hq
  cases q with
  | edge f =>
      have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven_seqOblIM hO (CoreMemDesign.clock_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq))
      have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
        CoreMemDesign.source_undriven_seqOblIM hO (CoreMemDesign.reset_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq) hr')
      simp only [CoreMemProc.firesIn, Bool.not_eq_true]
      exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' => (hfix r (hres r hr')).symm
  | event events body =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      rw [Array.getElem?_toList] at hi
      have hproc := hP.procs i (.event events body) hi
      cases hfe : coreMemEventEdge? events body with
      | none =>
          rw [CoreMemDesign.ProcOkI, hfe] at hproc
          exact False.elim hproc
      | some f =>
          have hf : f ∈ E.edgeProcs := CoreMemDesign.mem_edgeProcs.mpr
            ⟨.event events body, hq, hfe⟩
          have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven_seqOblIM hO
            (CoreMemDesign.clock_mem_sources hf)
          have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
            CoreMemDesign.source_undriven_seqOblIM hO (CoreMemDesign.reset_mem_sources hf hr')
          have heq := coreMemEventEdge?_spec hfe p s2
          simp only [CoreMemProc.firesIn, Bool.not_eq_true] at heq ⊢
          rw [heq.1]
          exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' =>
            (hfix r (hres r hr')).symm
  | _ => simp [CoreMemProc.firesIn]

theorem CoreMemDesign.slot_noFollowup_seqOblIC {E : CoreMemDesign} (hP : E.SeqProfileI)
    (hO : E.seqOblIC = true) {v p s1 s2 : SvState} {mv mv' : MemV} {r : ExecV} (hp : E.matV p = p)
    (hr : E.edgesV v p p mv E.processes.toList = .ok r)
    (h1 : E.settleV mv' (commitNba2 r.1 r.2.1) = .ok s1) (h2 : E.settleV mv' s1 = .ok s2) :
    E.firesAny p s2 = false := by
  have hfix := CoreMemDesign.round_frame hP hp hr h1 h2
  simp only [CoreMemDesign.firesAny, List.any_eq_false]
  intro q hq
  cases q with
  | edge f =>
      have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven_seqOblIC hO
        (CoreMemDesign.clock_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq))
      have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
        CoreMemDesign.source_undriven_seqOblIC hO
          (CoreMemDesign.reset_mem_sources (CoreMemDesign.edge_mem_edgeProcs hq) hr')
      simp only [CoreMemProc.firesIn, Bool.not_eq_true]
      exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' => (hfix r (hres r hr')).symm
  | event events body =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      rw [Array.getElem?_toList] at hi
      have hproc := hP.procs i (.event events body) hi
      cases hfe : coreMemEventEdge? events body with
      | none =>
          rw [CoreMemDesign.ProcOkI, hfe] at hproc
          exact False.elim hproc
      | some f =>
          have hf : f ∈ E.edgeProcs := CoreMemDesign.mem_edgeProcs.mpr
            ⟨.event events body, hq, hfe⟩
          have hclk : f.clock ∉ E.driven := CoreMemDesign.source_undriven_seqOblIC hO
            (CoreMemDesign.clock_mem_sources hf)
          have hres : ∀ r, f.reset = some r → r ∉ E.driven := fun r hr' =>
            CoreMemDesign.source_undriven_seqOblIC hO
              (CoreMemDesign.reset_mem_sources hf hr')
          have heq := coreMemEventEdge?_spec hfe p s2
          simp only [CoreMemProc.firesIn, Bool.not_eq_true] at heq ⊢
          rw [heq.1]
          exact CoreMemEdge.fires_of_agree (hfix _ hclk).symm fun r hr' =>
            (hfix r (hres r hr')).symm
  | _ => simp [CoreMemProc.firesIn]

/-! ## The refinement: the route's slot and cycle on views (under the obligations) -/

/-- **THE SLOT REFINEMENT, any number of events**: for a design of the clocked profile (any clocks, either edge) with
its obligations, from every coherent state with a coherent memory and every typed row (a data row or an instant, the
input discipline is not needed here), when the view-level slot succeeds the route's `step` succeeds, lands on exactly
that view and memory view, and stays coherent. The obligations are what make the route's in-slot loops stop
after their first round (`settleCanonical_seq`, `slot_noFollowup`); the step is read through `step_of_onePass` only. -/
theorem CoreMemDesign.step_seqI {E : CoreMemDesign} (hP : E.SeqProfileI)
    (hO : E.seqOblI = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧ E.memOf st'.memory = mv' ∧
      E.Coherent st' ∧ E.MemCoherent st'.memory := by
  have ht : E.topoC = true := (CoreMemDesign.seqOblI_spec hO).2.1
  simp only [CoreMemDesign.slotV, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨p0, h0, p, h1, ⟨pe, q, mq⟩, hq, s1, h2, s2, h3, rfl, rfl⟩ := hv
  dsimp only at h2 h3
  -- the inputs (no memory is an input port)
  have hmi : E.applyMemoryInputs entry st.memory = st.memory := E.applyMemoryInputs_id hP.mems entry st.memory
  have hTin : E.scalar.Typed (E.scalar.applyInputs st.scalar entry) := hc.typed.applyInputs entry
  have hvin : E.scalar.view (E.scalar.applyInputs st.scalar entry) =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) :=
    Elab.view_applyInputs hP.names hP.four hc.typed hty
  have hci : E.Coherent (E.inputState st entry) := E.normalizeScalar_coherent _ hTin
  have hvi : E.scalar.view (E.inputState st entry).scalar =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) := by
    rw [CoreMemDesign.inputState, E.normalizeScalar_view, hvin]
  have hmemi : (E.inputState st entry).memory = st.memory := hmi
  -- the region before the edge
  obtain ⟨st0, hs0, hv0, hc0, hm0⟩ := CoreMemDesign.settleCanonical_seq hP ht hci (by rw [hmemi]; exact hmc)
    (by rw [hvi, hmemi]; exact h0)
  rw [hmemi] at hm0
  obtain ⟨st1, hs1, hv1, hc1, hm1⟩ := CoreMemDesign.settleCanonical_seq hP ht hc0 (by rw [hm0]; exact hmc)
    (by rw [hv0, hm0]; exact h1)
  rw [hm0] at hm1
  -- the edge round
  obtain ⟨st2, hedge, hv2, hc2, hm2, hrec⟩ := CoreMemDesign.runEdges_V hP.names hP.four
    (E.scalar.view st.scalar) (E.scalar.view st1.scalar) E.processes.toList hP.shapes st1 pe q mq hc1
    (by rw [hm1]; exact hmc) (by rw [hv1, hm1]; exact hq)
  rw [hm1] at hm2
  -- the commit: scalar updates
  have hT2 : E.scalarEdge.base.Typed st2.scalar := by rw [hP.base]; exact hc2.typed
  have hTc : E.scalar.Typed (E.scalarEdge.commit st2.scalar q) := by
    have := Elab1.typed_commit (E := E.scalarEdge) q hT2
    rwa [hP.base] at this
  have hvc : E.scalar.view (E.scalarEdge.commit st2.scalar q) = commitNba2 pe q := by
    have := Elab1.view_commit (E := E.scalarEdge) (by rw [hP.base]; exact hP.four) q hT2
    rw [hP.base] at this
    rw [this, hv2]
  have hcc := E.normalizeScalar_coherent st2 hTc
  -- the commit: memory records
  obtain ⟨m', hcm, hmc', hvm⟩ := CoreMemDesign.commitNba_V hP.mems mq st2.memory (by rw [hm2]; exact hmc) hrec
  rw [hm2] at hvm
  have hcs : E.Coherent (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m') := hcc.with_memory m'
  have hvs : E.scalar.view (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m').scalar = commitNba2 pe q := by
    show E.scalar.view (E.normalizeScalar st2 (E.scalarEdge.commit st2.scalar q)).scalar = _
    rw [E.normalizeScalar_view, hvc]
  have hms : (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m').memory = m' := rfl
  -- the region after the edge
  obtain ⟨st3, hs3, hv3, hc3, hm3⟩ := CoreMemDesign.settleCanonical_seq hP ht hcs (by rw [hms]; exact hmc')
    (by rw [hvs, hms, hvm]; exact h2)
  rw [hms] at hm3
  obtain ⟨st4, hs4, hv4, hc4, hm4⟩ := CoreMemDesign.settleCanonical_seq hP ht hc3 (by rw [hm3]; exact hmc')
    (by rw [hv3, hm3, hvm]; exact h3)
  refine ⟨st4, ?_, hv4, by rw [hm4, hm3, hvm], hc4, by rw [hm4, hm3]; exact hmc'⟩
  -- no follow-up event: the step is its first round
  have hnf := CoreMemDesign.slot_noFollowup hP hO (CoreMemDesign.matV_settleV hP.names hP.four h1) hq h2 h3
  have hcomb := CoreMemDesign.seqOblI_noComb hO
  exact CoreMemDesign.step_of_onePass hcomb hP.hasImplicit
    (CoreMemDesign.seqOblI_regionOrderGuard hO) hs0 hs1 hedge hcm hs3 hs4
    (by rw [hv1, hv4]; exact hnf)

theorem CoreMemDesign.step_seqIM {E : CoreMemDesign} (hP : E.SeqProfileI)
    (hO : E.seqOblIM = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧ E.memOf st'.memory = mv' ∧
      E.Coherent st' ∧ E.MemCoherent st'.memory := by
  have ht : E.topoC = true := (CoreMemDesign.seqOblIM_spec hO).2.1
  simp only [CoreMemDesign.slotV, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨p0, h0, p, h1, ⟨pe, q, mq⟩, hq, s1, h2, s2, h3, rfl, rfl⟩ := hv
  dsimp only at h2 h3
  -- the inputs (no memory is an input port)
  have hmi : E.applyMemoryInputs entry st.memory = st.memory := E.applyMemoryInputs_id hP.mems entry st.memory
  have hTin : E.scalar.Typed (E.scalar.applyInputs st.scalar entry) := hc.typed.applyInputs entry
  have hvin : E.scalar.view (E.scalar.applyInputs st.scalar entry) =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) :=
    Elab.view_applyInputs hP.names hP.four hc.typed hty
  have hci : E.Coherent (E.inputState st entry) := E.normalizeScalar_coherent _ hTin
  have hvi : E.scalar.view (E.inputState st entry).scalar =
      applyInputs2 E.scalar.toDesign2 entry (E.scalar.view st.scalar) := by
    rw [CoreMemDesign.inputState, E.normalizeScalar_view, hvin]
  have hmemi : (E.inputState st entry).memory = st.memory := hmi
  -- the region before the edge
  obtain ⟨st0, hs0, hv0, hc0, hm0⟩ := CoreMemDesign.settleCanonical_seq hP ht hci (by rw [hmemi]; exact hmc)
    (by rw [hvi, hmemi]; exact h0)
  rw [hmemi] at hm0
  obtain ⟨st1, hs1, hv1, hc1, hm1⟩ := CoreMemDesign.settleCanonical_seq hP ht hc0 (by rw [hm0]; exact hmc)
    (by rw [hv0, hm0]; exact h1)
  rw [hm0] at hm1
  -- the edge round
  obtain ⟨st2, hedge, hv2, hc2, hm2, hrec⟩ := CoreMemDesign.runEdges_V hP.names hP.four
    (E.scalar.view st.scalar) (E.scalar.view st1.scalar) E.processes.toList hP.shapes st1 pe q mq hc1
    (by rw [hm1]; exact hmc) (by rw [hv1, hm1]; exact hq)
  rw [hm1] at hm2
  -- the commit: scalar updates
  have hT2 : E.scalarEdge.base.Typed st2.scalar := by rw [hP.base]; exact hc2.typed
  have hTc : E.scalar.Typed (E.scalarEdge.commit st2.scalar q) := by
    have := Elab1.typed_commit (E := E.scalarEdge) q hT2
    rwa [hP.base] at this
  have hvc : E.scalar.view (E.scalarEdge.commit st2.scalar q) = commitNba2 pe q := by
    have := Elab1.view_commit (E := E.scalarEdge) (by rw [hP.base]; exact hP.four) q hT2
    rw [hP.base] at this
    rw [this, hv2]
  have hcc := E.normalizeScalar_coherent st2 hTc
  -- the commit: memory records
  obtain ⟨m', hcm, hmc', hvm⟩ := CoreMemDesign.commitNba_V hP.mems mq st2.memory (by rw [hm2]; exact hmc) hrec
  rw [hm2] at hvm
  have hcs : E.Coherent (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m') := hcc.with_memory m'
  have hvs : E.scalar.view (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m').scalar = commitNba2 pe q := by
    show E.scalar.view (E.normalizeScalar st2 (E.scalarEdge.commit st2.scalar q)).scalar = _
    rw [E.normalizeScalar_view, hvc]
  have hms : (E.committedState ⟨st2, q, mq.map E.memRec, []⟩ m').memory = m' := rfl
  -- the region after the edge
  obtain ⟨st3, hs3, hv3, hc3, hm3⟩ := CoreMemDesign.settleCanonical_seq hP ht hcs (by rw [hms]; exact hmc')
    (by rw [hvs, hms, hvm]; exact h2)
  rw [hms] at hm3
  obtain ⟨st4, hs4, hv4, hc4, hm4⟩ := CoreMemDesign.settleCanonical_seq hP ht hc3 (by rw [hm3]; exact hmc')
    (by rw [hv3, hm3, hvm]; exact h3)
  refine ⟨st4, ?_, hv4, by rw [hm4, hm3, hvm], hc4, by rw [hm4, hm3]; exact hmc'⟩
  -- no follow-up event: the step is its first round
  have hnf := CoreMemDesign.slot_noFollowup_seqOblIM hP hO (CoreMemDesign.matV_settleV hP.names hP.four h1) hq h2 h3
  have hcomb := CoreMemDesign.seqOblIM_noComb hO
  exact CoreMemDesign.step_of_onePass hcomb hP.hasImplicit
    (CoreMemDesign.seqOblIM_regionOrderGuard hO) hs0 hs1 hedge hcm hs3 hs4
    (by rw [hv1, hv4]; exact hnf)

#print axioms CoreMemDesign.step_seqI

theorem CoreMemDesign.step_seqI_prev {E : CoreMemDesign}
    (hP : E.SeqProfileI_prev) (hO : E.seqOblI = true)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.memOf st'.memory = mv' ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  exact CoreMemDesign.step_seqI hP.toSeqProfileI hO hc hmc hty hv

theorem CoreMemDesign.step_seqIC_of_noComb {E : CoreMemDesign}
    (hP : E.SeqProfileI) (hO : E.seqOblIC = true)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.memOf st'.memory = mv' ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  exact CoreMemDesign.step_seqI hP (CoreMemDesign.seqOblIC_to_seqOblI_of_noComb hO hno)
    hc hmc hty hv

theorem CoreMemDesign.step_seqIMC_of_noComb {E : CoreMemDesign}
    (hP : E.SeqProfileI) (hO : E.seqOblIMC = true)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.memOf st'.memory = mv' ∧ E.Coherent st' ∧ E.MemCoherent st'.memory := by
  exact CoreMemDesign.step_seqIM hP (CoreMemDesign.seqOblIMC_to_seqOblIM_of_noComb hO hno)
    hc hmc hty hv

/-! The concrete confluence bridge for the first honest clocked class.  The
continuous-assignment region is settled before and after the edge, and the
only schedule choice is the order of the edge processes' NBA evaluations.
`edgesV_order` supplies the local commutation from `seqOblI`'s disjoint-driver
and edge-order guards.  The theorem below carries that result through the
actual `CoreMemDesign.step`, so it is not a statement about a detached
relation or a source-order surrogate.  The synthesis reading is the same
boundary as IEEE 1364.1-2002 §5.2.2 and Annex B.1: edge-sensitive storage uses
nonblocking updates, while independent procedural interleavings remain open
when blocking assignments create a dependency. -/
theorem CoreMemDesign.edge_schedule_refines_step {E : CoreMemDesign}
    (hP : E.SeqProfileI) (hO : E.seqOblI = true)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry)
    {v' : SvState} {mv' : MemV}
    (hslot : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv'))
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList) :
    ∃ p r r' st',
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) E.processes.toList = .ok r ∧
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.memOf st'.memory = mv' := by
  obtain ⟨st', hstep, hvstep, hmstep, -, -⟩ :=
    CoreMemDesign.step_seqI hP hO hc hmc hty hslot
  have hslot' := hslot
  simp only [CoreMemDesign.slotV, Res.bind_eq_ok] at hslot'
  obtain ⟨p0, hp0, p, hp, r, hr, s1, hs1, s2, hs2, hout⟩ := hslot'
  have hmatp : E.matV p = p := CoreMemDesign.matV_settleV hP.names hP.four hp
  have hviewp : E.scalar.view (E.storeFromView p) = p := by
    rw [E.view_storeFromView, hmatp]
  have hnames : (p.map Prod.fst).Nodup := by
    rw [← hviewp, E.scalar.keys_view]
    exact hP.names
  obtain ⟨r', hr', hcommit, -⟩ :=
    CoreMemDesign.edgesV_order (v := p) hO hσ hnames hr
  exact ⟨p, r, r', st', hr, hr', hcommit, hstep, hvstep, hmstep⟩

#print axioms CoreMemDesign.edge_schedule_refines_step

/-! The memory-aware successor carries the same edge-order refinement while
    retaining declaration identity and issue-time memory NBA records.  The
    evaluator receipt is explicit because the parser-side admission bit alone
    does not assert that a memory body ran successfully. -/
theorem CoreMemDesign.edge_schedule_refines_step_memory {E : CoreMemDesign}
    (hP : E.SeqProfileI) (hO : E.seqOblIM = true)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry)
    {v' : SvState} {mv' : MemV}
    (hslot : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv'))
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList)
    (hlocal : ∀ (f : CoreMemEdge) (view result : SvState) (q : NbaQueue2) (mq : MemQV),
      E.execV E.env view (E.memOf st.memory) f.body = .ok (result, q, mq) →
      result = view ∧ (∀ u ∈ q, u.1 ∈ f.body.writes) ∧
        (∀ u ∈ mq, u.1 ∈ f.body.writes)) :
    ∃ p r r' st',
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) E.processes.toList = .ok r ∧
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      commitMemV (E.memOf st.memory) r'.2.2 = commitMemV (E.memOf st.memory) r.2.2 ∧
      E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧ E.memOf st'.memory = mv' := by
  obtain ⟨st', hstep, hvstep, hmstep, -, -⟩ :=
    CoreMemDesign.step_seqIM hP hO hc hmc hty hslot
  have hslot' := hslot
  simp only [CoreMemDesign.slotV, Res.bind_eq_ok] at hslot'
  obtain ⟨p0, hp0, p, hp, r, hr, s1, hs1, s2, hs2, hout⟩ := hslot'
  have hmatp : E.matV p = p := CoreMemDesign.matV_settleV hP.names hP.four hp
  have hviewp : E.scalar.view (E.storeFromView p) = p := by
    rw [E.view_storeFromView, hmatp]
  have hnames : (p.map Prod.fst).Nodup := by
    rw [← hviewp, E.scalar.keys_view]
    exact hP.names
  have hnd : (E.processes.toList.flatMap CoreMemProc.targets).Nodup := by
    have hd := (CoreMemDesign.seqOblIM_spec hO).1
    have hdriven : E.driven.Nodup := of_decide_eq_true hd
    simpa [CoreMemDesign.driven] using hdriven
  obtain ⟨r', hr', hcs, hcm⟩ :=
    CoreMemDesign.edgesV_order_memory_seqOblIM hO hσ hnames hnd
      (fun f result q mq hrun => hlocal f p result q mq hrun) hr
  exact ⟨p, r, r', st', hr, hr', hcs, hcm, hstep, hvstep, hmstep⟩

#print axioms CoreMemDesign.edge_schedule_refines_step_memory

/-! The same bridge with the individual admission guards exposed at the theorem
boundary.  This keeps the concrete class auditable: unique drivers, acyclic
continuous assignments, undriven event sources, source-read/self-read safety,
edge-order independence, and converted source nodes are separate premises. -/
theorem CoreMemDesign.edge_schedule_refines_step_guarded {E : CoreMemDesign}
    (hP : E.SeqProfileI)
    (hdrivers : E.oblDrivers = true) (htopo : E.topoC = true)
    (hinputs : E.oblInputsUndriven = true) (hsources : E.oblSources = true)
    (hreads : E.oblNoSourceRead = true) (hedge : E.oblEdgeOrder = true)
    (hconverted : E.oblConverted = true) (hcomb : E.hasComb = false)
    (hguard : E.regionOrderGuard = false)
    {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry)
    {v' : SvState} {mv' : MemV}
    (hslot : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv'))
    {ps : List CoreMemProc} (hσ : ps.Perm E.processes.toList) :
    ∃ p r r' st',
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) E.processes.toList = .ok r ∧
      E.edgesV (E.scalar.view st.scalar) p p (E.memOf st.memory) ps = .ok r' ∧
      commitNba2 r'.1 r'.2.1 = commitNba2 r.1 r.2.1 ∧
      E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧
      E.memOf st'.memory = mv' := by
  have hO : E.seqOblI = true := by
    simp [CoreMemDesign.seqOblI, hdrivers, htopo, hinputs, hsources, hreads, hedge, hconverted, hcomb,
      hguard]
  exact CoreMemDesign.edge_schedule_refines_step hP hO hc hmc hty hslot hσ

#print axioms CoreMemDesign.edge_schedule_refines_step_guarded

/-! A two-process local diamond, extracted from the admitted edge class.  The
source and swapped pair are both legal process orders, and `seqOblI` supplies
the disjoint-driver/whole-NBA guard that makes their committed scalar and
memory views equal.  This is the concrete commutation fact used when a
scheduler chooses either enabled edge process first. -/
theorem CoreMemDesign.edgesV_local_diamond {E : CoreMemDesign}
    (hO : E.seqOblI = true) {p q : CoreMemProc} {rest : List CoreMemProc}
    (hσ : (q :: p :: rest).Perm E.processes.toList)
    {before after v : SvState} {mv : MemV} (hv : (v.map Prod.fst).Nodup) {r : ExecV}
    (h : E.edgesV before after v mv E.processes.toList = .ok r) :
    ∃ r₁ r₂,
      E.edgesV before after v mv (p :: q :: rest) = .ok r₁ ∧
      E.edgesV before after v mv (q :: p :: rest) = .ok r₂ ∧
      commitNba2 r₁.1 r₁.2.1 = commitNba2 r₂.1 r₂.2.1 ∧
      commitMemV mv r₁.2.2 = commitMemV mv r₂.2.2 := by
  have hpσ : (p :: q :: rest).Perm E.processes.toList := by
    exact (List.Perm.swap p q rest).symm.trans hσ
  obtain ⟨r₁, h₁, hc₁, hm₁⟩ := CoreMemDesign.edgesV_order hO hpσ hv h
  obtain ⟨r₂, h₂, hc₂, hm₂⟩ := CoreMemDesign.edgesV_order hO hσ hv h
  exact ⟨r₁, r₂, h₁, h₂, hc₁.trans hc₂.symm, hm₁.trans hm₂.symm⟩

#print axioms CoreMemDesign.edgesV_local_diamond

/-- **THE SLOT REFINEMENT, single clock**: `step_seqI` at the single-clock profile and obligations. -/
theorem CoreMemDesign.step_seq {E : CoreMemDesign} {clk : String} (hP : E.SeqProfile clk)
    (hO : E.seqOblB clk = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {entry : SvState} (hty : EntryTyped E.scalar.toDesign2 entry) {v' : SvState} {mv' : MemV}
    (hv : E.slotV (E.scalar.view st.scalar) (E.memOf st.memory) entry = .ok (v', mv')) :
    ∃ st', E.step st entry = .ok st' ∧ E.scalar.view st'.scalar = v' ∧ E.memOf st'.memory = mv' ∧
      E.Coherent st' ∧ E.MemCoherent st'.memory :=
  CoreMemDesign.step_seqI hP.toSeqProfileI (CoreMemDesign.seqOblB_I hO) hc hmc hty hv

#print axioms CoreMemDesign.step_seq

/-- **THE CYCLE REFINEMENT (the cycle model derived from E)**: for a design of the clocked profile with its obligations,
from every coherent state with a coherent memory, for every typed data entry, when the view-level cycle gives
`(pre, post)` the route's two slots succeed, land on exactly `pre` and `post` (views and memory views), and stay
coherent. -/
theorem CoreMemDesign.cycleMV_refines {E : CoreMemDesign} {clk : String} (hP : E.SeqProfile clk)
    (hO : E.seqOblB clk = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {data : SvState} (hlow : EntryTyped E.scalar.toDesign2 (lowEntry clk data))
    (hhigh : EntryTyped E.scalar.toDesign2 (highEntry clk)) {pre post : SvState × MemV}
    (hv : E.cycleMV clk (E.scalar.view st.scalar, E.memOf st.memory) data = .ok (pre, post)) :
    ∃ s1 s2, E.step st (lowEntry clk data) = .ok s1 ∧ E.step s1 (highEntry clk) = .ok s2 ∧
      (E.scalar.view s1.scalar, E.memOf s1.memory) = pre ∧ (E.scalar.view s2.scalar, E.memOf s2.memory) = post ∧
      E.Coherent s1 ∧ E.Coherent s2 ∧ E.MemCoherent s1.memory ∧ E.MemCoherent s2.memory := by
  simp only [CoreMemDesign.cycleMV_slots, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨⟨v1, m1⟩, h1, ⟨v2, m2⟩, h2, rfl, rfl⟩ := hv
  obtain ⟨s1, hs1, hv1, hm1, hc1, hmc1⟩ := CoreMemDesign.step_seq hP hO hc hmc hlow h1
  obtain ⟨s2, hs2, hv2, hm2, hc2, hmc2⟩ :=
    CoreMemDesign.step_seq hP hO hc1 hmc1 hhigh (by rw [hv1, hm1]; exact h2)
  exact ⟨s1, s2, hs1, hs2, by rw [hv1, hm1], by rw [hv2, hm2], hc1, hc2, hmc1, hmc2⟩

#print axioms CoreMemDesign.cycleMV_refines

/-- The memory-aware cycle refinement uses the semantic edge-order certificate
`seqOblIM`; unlike `cycleMV_refines`, it does not require the syntactic
scalar-only `oblEdgeOrder` bit. -/
theorem CoreMemDesign.cycleMV_refines_IM {E : CoreMemDesign} {clk : String} (hP : E.SeqProfile clk)
    (hO : E.seqOblIM = true) {st : CoreMemState} (hc : E.Coherent st) (hmc : E.MemCoherent st.memory)
    {data : SvState} (hlow : EntryTyped E.scalar.toDesign2 (lowEntry clk data))
    (hhigh : EntryTyped E.scalar.toDesign2 (highEntry clk)) {pre post : SvState × MemV}
    (hv : E.cycleMV clk (E.scalar.view st.scalar, E.memOf st.memory) data = .ok (pre, post)) :
    ∃ s1 s2, E.step st (lowEntry clk data) = .ok s1 ∧ E.step s1 (highEntry clk) = .ok s2 ∧
      (E.scalar.view s1.scalar, E.memOf s1.memory) = pre ∧
      (E.scalar.view s2.scalar, E.memOf s2.memory) = post ∧
      E.Coherent s1 ∧ E.Coherent s2 ∧ E.MemCoherent s1.memory ∧ E.MemCoherent s2.memory := by
  simp only [CoreMemDesign.cycleMV_slots, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨⟨v1, m1⟩, h1, ⟨v2, m2⟩, h2, rfl, rfl⟩ := hv
  obtain ⟨s1, hs1, hv1, hm1, hc1, hmc1⟩ := CoreMemDesign.step_seqIM hP.toSeqProfileI hO hc hmc hlow h1
  obtain ⟨s2, hs2, hv2, hm2, hc2, hmc2⟩ :=
    CoreMemDesign.step_seqIM hP.toSeqProfileI hO hc1 hmc1 hhigh (by rw [hv1, hm1]; exact h2)
  exact ⟨s1, s2, hs1, hs2, by rw [hv1, hm1], by rw [hv2, hm2], hc1, hc2, hmc1, hmc2⟩

#print axioms CoreMemDesign.cycleMV_refines_IM

/-- **THE CYCLE REFINEMENT, without memories**: from every coherent state, for every typed data entry, when the
view-level cycle gives `(pre, post)` the route's two slots succeed, land on exactly `pre` and `post`, and stay
coherent. -/
theorem CoreMemDesign.cycle_of_seqProfile {E : CoreMemDesign} {clk : String} (hP : E.SeqProfile clk)
    (hO : E.seqOblB clk = true) (hm : E.memories.toList = []) {st : CoreMemState} (hc : E.Coherent st)
    {data : SvState} (hlow : EntryTyped E.scalar.toDesign2 (lowEntry clk data))
    (hhigh : EntryTyped E.scalar.toDesign2 (highEntry clk))
    {pre post : SvState} (hv : E.cycleV clk (E.scalar.view st.scalar) data = .ok (pre, post)) :
    ∃ s1 s2, E.step st (lowEntry clk data) = .ok s1 ∧ E.step s1 (highEntry clk) = .ok s2 ∧
      E.scalar.view s1.scalar = pre ∧ E.scalar.view s2.scalar = post ∧ E.Coherent s1 ∧ E.Coherent s2 := by
  simp only [CoreMemDesign.cycleV, Res.bind_eq_ok, Res.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨⟨⟨v1, m1⟩, ⟨v2, m2⟩⟩, h, rfl, rfl⟩ := hv
  obtain ⟨s1, s2, hs1, hs2, hp1, hp2, hc1, hc2, -, -⟩ := CoreMemDesign.cycleMV_refines hP hO hc
    (CoreMemDesign.memCoherent_noMem hm _) hlow hhigh (by rw [CoreMemDesign.memOf_noMem hm]; exact h)
  simp only [Prod.mk.injEq] at hp1 hp2
  exact ⟨s1, s2, hs1, hs2, hp1.1, hp2.1, hc1, hc2⟩

#print axioms CoreMemDesign.cycle_of_seqProfile

/-! A one-cycle scalar refinement from the canonical startup state.  The
`Design2` value is only the public scalar projection: the actual two slot
steps are still the canonical `CoreMemDesign.step` route. -/
theorem CoreMemDesign.initial_cycle_refines_design2
    (E : CoreMemDesign)
    (hnd : (E.scalar.decls.toList.map Decl.name).Nodup)
    (hinit : InitTyped E.scalar.toDesign2)
    {clk : String} (hP : E.SeqProfile clk) (hO : E.seqOblB clk = true)
    (hm : E.memories.toList = [])
    {data : SvState} (hlow : EntryTyped E.scalar.toDesign2 (lowEntry clk data))
    (hhigh : EntryTyped E.scalar.toDesign2 (highEntry clk))
    {pre post : SvState}
    (hv : E.cycleV clk (initState2 E.scalar.toDesign2) data = .ok (pre, post)) :
    ∃ s1 s2,
      E.step E.initial (lowEntry clk data) = .ok s1 ∧
      E.step s1 (highEntry clk) = .ok s2 ∧
      E.scalar.view s1.scalar = pre ∧ E.scalar.view s2.scalar = post ∧
      E.Coherent s1 ∧ E.Coherent s2 ∧
      E.scalar.view E.initial.scalar = initState2 E.scalar.toDesign2 := by
  have hview := E.initial_view_refines_design2 hnd hinit
  have hv' : E.cycleV clk (E.scalar.view E.initial.scalar) data = .ok (pre, post) := by
    simpa [hview] using hv
  obtain ⟨s1, s2, hs1, hs2, hp1, hp2, hc1, hc2⟩ :=
    CoreMemDesign.cycle_of_seqProfile hP hO hm (E.initial_coherent) hlow hhigh hv'
  exact ⟨s1, s2, hs1, hs2, hp1, hp2, hc1, hc2, hview⟩

#print axioms CoreMemDesign.initial_cycle_refines_design2

/-- **The route's time-zero state on the clocked profile** (no `$readmemh`) is the canonical quiescent settle of its continuous assigns
(§§4.5 and 10.3) from the x start `CoreMemDesign.initial` (`initialState_of_quiet`): when the view-level pass `settleV` gives `v`
on the x start, the time-zero state exists, its view is `v`, its memory is the x start's (every memory its typed x/z
block), and it is coherent with a coherent memory. So it is one of the run judgment's start states: every `SeqRunsOn`
claim (`SeqRunsI`, `SeqRunsM`, `SeqRuns`) holds from it. -/
theorem CoreMemDesign.SeqProfileI.initialState {E : CoreMemDesign} (hP : E.SeqProfileI) (ht : E.topoC = true)
    (hrm : E.readmemh = []) (hdi : E.declInitializers = [])
    {v : SvState} (hv : E.settleV (E.memOf E.initial.memory) (E.scalar.view E.initial.scalar) = .ok v)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body) :
    ∃ st, E.initialState = .ok st ∧ E.scalar.view st.scalar = v ∧ st.memory = E.initial.memory ∧ E.Coherent st ∧
      E.MemCoherent st.memory := by
  have hmc := CoreMemDesign.initial_memCoherent hP.mems
  obtain ⟨st, hs, hvs, hc, hm⟩ := CoreMemDesign.settleCanonical_seq hP ht E.initial_coherent hmc hv
  refine ⟨st, ?_, hvs, hm, hc, by rw [hm]; exact hmc⟩
  rw [CoreMemDesign.initialState_of_quiet (fun p hp b h => by
    subst h; exact absurd (hP.shapes _ hp) (by simp [CoreMemDesign.ProcShapeI]))
      (hP.hasComb_of_noComb hno) hP.hasImplicit hrm]
  simp only [hdi, CoreMemDesign.execDeclInitializers, Res.ok_bind]
  exact hs

#print axioms CoreMemDesign.SeqProfileI.initialState

theorem CoreMemDesign.SeqProfileI_prev.initialState {E : CoreMemDesign}
    (hP : E.SeqProfileI_prev) (ht : E.topoC = true)
    (hrm : E.readmemh = []) (hdi : E.declInitializers = []) {v : SvState}
    (hv : E.settleV (E.memOf E.initial.memory) (E.scalar.view E.initial.scalar) = .ok v)
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body) :
    ∃ st, E.initialState = .ok st ∧ E.scalar.view st.scalar = v ∧ st.memory = E.initial.memory ∧
      E.Coherent st ∧ E.MemCoherent st.memory := by
  exact hP.toSeqProfileI.initialState ht hrm hdi hv hno

/-- `SeqProfileI.initialState` on the single-clock profile. -/
theorem CoreMemDesign.SeqProfile.initialState {E : CoreMemDesign} {clk : String} (hP : E.SeqProfile clk)
    (hO : E.seqOblB clk = true) (hrm : E.readmemh = []) (hdi : E.declInitializers = []) {v : SvState}
    (hv : E.settleV (E.memOf E.initial.memory) (E.scalar.view E.initial.scalar) = .ok v) :
    ∃ st, E.initialState = .ok st ∧ E.scalar.view st.scalar = v ∧ st.memory = E.initial.memory ∧ E.Coherent st ∧
      E.MemCoherent st.memory :=
  hP.toSeqProfileI.initialState (CoreMemDesign.seqOblI_spec (CoreMemDesign.seqOblB_I hO)).2.1 hrm hdi hv
    (by
      intro p hp body
      have h := CoreMemDesign.seqOblB_noComb hO
      simp only [CoreMemDesign.hasComb, List.any_eq_false] at h
      have := h p hp
      cases p <;> simp_all)


#print axioms CoreMemDesign.SeqProfile.initialState

/-- **The time-zero state is settled** under the topological obligation (`topoC`, part of `seqOblI` and `seqOblB`):
one more view-level pass changes nothing (`settleV_idem`), and the route's own continuous-assign region
(`settleCanonical`, the slots' quiesce loop) run from the time-zero state lands on the same view. No continuous
assignment is out of date at time zero (§4.5, §10.3). -/
theorem CoreMemDesign.SeqProfileI.initialState_settled {E : CoreMemDesign} (hP : E.SeqProfileI)
    (ht : E.topoC = true) (hrm : E.readmemh = []) (hdi : E.declInitializers = []) {v : SvState}
    (hno : ∀ p ∈ E.processes.toList, ∀ body, p ≠ .comb body ∧ p ≠ .latch body)
    (hv : E.settleV (E.memOf E.initial.memory) (E.scalar.view E.initial.scalar) = .ok v) :
    ∃ st, E.initialState = .ok st ∧ E.scalar.view st.scalar = v ∧ E.settleV (E.memOf st.memory) v = .ok v ∧
      ∃ st', E.settleCanonical E.env E.elems st E.processes.toList = .ok st' ∧ E.scalar.view st'.scalar = v := by
  obtain ⟨st, hs, hvs, hm, hc, hmc⟩ := hP.initialState ht hrm hdi hv hno
  have hidem : E.settleV (E.memOf st.memory) v = .ok v := by
    rw [hm]
    exact CoreMemDesign.settleV_idem ht (CoreMemDesign.matV_view hP.names hP.four E.initial_coherent.typed) hv
  obtain ⟨st', hs', hv', -, -⟩ := CoreMemDesign.settleCanonical_seq hP ht hc hmc (by rw [hvs]; exact hidem)
  exact ⟨st, hs, hvs, hidem, st', hs', hv'⟩

#print axioms CoreMemDesign.SeqProfileI.initialState_settled

end LeanModels.Sv.Kernel
