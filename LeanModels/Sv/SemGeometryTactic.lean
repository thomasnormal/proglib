import LeanModels.Sv.SemGeometryProof
import Lean

namespace LeanModels.Sv.SemGeometry
open CombView

def pointEnv (d : PDesign) (p : String) (n : Int) : IEnv :=
  let env : IEnv := { int32 := true, nvals := [(p, (n, 32, true))], pwidths := [(p, 32)] }
  { env with dims := dimTableFast env d.decls }

theorem pointEnv_of {d : PDesign} {p : String} {n : Int}
    (h : d.paramEnv2 [n] = .ok (pointEnv d p (canonInt 32 true n))) (hn : InR32 n) :
    d.paramEnv2 [n] = .ok (pointEnv d p n) := by
  rwa [canonInt32_of_range hn] at h

theorem loop_of {child : IEnv → PInst → Res Unit} {env : IEnv}
    {N : Nat} {body : List GenItem} {g p : String} {label : Option String} {rc : Option Nat}
    (mode : env.int32 = true) (h : ∀ i, IntB (env.bindVal g i) p (N : Int))
    (hn : (N : Int) < 2147483648)
    (hbody : ∀ i ∈ intRange 0 N, items child env { genvars := [(g, i)] } (PDesign.surfaceFuel [N]) body = .ok ()) :
    items child env {} (PDesign.surfaceFuel [N])
      [.genFor label g (.int 0) (.binary .slt (.genvarRef g) (.paramRef p none))
        (.unary .inc (.genvarRef g)) rc body] = .ok () := by
  have hh := ascending_loop mode h hn
  exact loop_ok_of_body _ _ _ _ _ _ _ _ _ mode hh.1 hh.2 hbody

open LeanModels.Sv.Gen2 in
macro "sv_sem_geometry " d:ident p:str n:term:max h:ident : tactic =>
  `(tactic| (
    refine flat_of (pointEnv_of (d := $d) (p := $p) (n := ($n : Int)) rfl ⟨by omega, $h⟩)
      rfl rfl rfl rfl rfl ?_ ?_
    · have hval := canonInt32_of_range (v := ($n : Int)) ⟨by omega, $h⟩
      have hm := canonInt32_of_range (v := ($n : Int) - 1) ⟨by omega, by omega⟩
      intro pd hp ws
      simp only [$d:ident, List.mem_cons, List.not_mem_nil, or_false] at hp
      repeat' (rcases hp with rfl | hp)
      all_goals try subst pd
      all_goals
        refine ⟨_, _, _, rfl, rfl, rfl, ?_, rfl⟩
        first
        | rfl
        | simp [evalMemDims, evalMemDim, evalConstInt, constCalls, PExpr.elabConst, pointEnv,
            evalIntExact, evalIntExactRec, SymBinOp.intArith, PExpr.isIntExact,
            IEnv.exactIntVal?, except_ok_bind, except_pure, List.lookup, hval, hm, show canonInt 32 true 1 = 1 by rfl]
    · intro ws
      first
      | rfl
      | refine loop_of (N := $n) (p := $p) rfl (fun i => Or.inr ⟨rfl, rfl, by simp [pointEnv]⟩) $h ?_
        intro i hi
        rfl))

/-- Look up a declaration without normalizing the widths of its entire
prefix. The table builder clears the dimension field before each step.
The premise holds for every possible preceding width table. -/
theorem fast_lookup (e : IEnv) (pd : PDecl) (ds : List PDecl)
    (hn : (ds.map PDecl.name).Nodup) (hp : pd ∈ ds)
    {dims : List PDim} {r : Option Nat} {es : List (Int × Int)}
    (ht : pd.type = .packed dims r)
    (h : ∀ ws, evalDims { e with dims := [], widths := ws } dims = .ok es) :
    ∀ ws, (dimTableFast { e with dims := [], widths := ws } ds).lookup pd.name = some es := by
  induction ds with
  | nil => simp at hp
  | cons hd ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    intro ws
    rcases List.mem_cons.mp hp with he | hp
    · subst hd
      rw [dimTableFast]
      simp only [ht, h ws, List.lookup, beq_self_eq_true]
    · have hne : (pd.name == hd.name) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro he
        exact hn.1 (he ▸ List.mem_map_of_mem (f := PDecl.name) hp)
      have hh := ih hn.2 hp
      rw [dimTableFast]
      dsimp only
      split
      · split
        · simp only [List.lookup, hne]
          split <;> exact hh _
        · split <;> exact hh _
      · split <;> exact hh _

theorem equal_labels {env : IEnv} {ds : List PDim} {xs ys : List (Int × Int)}
    (h : evalMemDims env ds = .ok ys) (he : ys = xs) :
    evalMemDims env ds = .ok xs := he ▸ h

theorem signed_canon {v : Int} (hl : -2147483648 ≤ v) (hh : v < 2147483648) :
    canonInt 32 true v = v := CombView.canonInt32_of_range ⟨hl, hh⟩

theorem packed_entry {e : IEnv} {pd : PDecl} {ds : List PDecl}
    (htab : e.dims = dimTableFast { e with dims := [] } ds)
    (hn : (ds.map PDecl.name).Nodup) (hp : pd ∈ ds)
    (h : ∃ dims r es, pd.type = .packed dims r ∧ pd.unpackedDims = [] ∧
        ∀ ws tab, evalDims { e with widths := ws, dims := tab } dims = .ok es ∧
          evalMemDims { e with widths := ws, dims := tab } dims = .ok es) :
    ∀ ws, ∃ dims r es, pd.type = .packed dims r ∧ pd.unpackedDims = [] ∧
        evalDims { e with widths := ws } dims = .ok es ∧
        evalMemDims { e with widths := ws } dims = .ok es ∧ e.dims.lookup pd.name = some es := by
  obtain ⟨dims, r, es, ht, hu, he⟩ := h
  intro ws
  refine ⟨dims, r, es, ht, hu, (he ws e.dims).1, (he ws e.dims).2, ?_⟩
  rw [htab]
  exact fast_lookup e pd ds hn hp ht (fun w => (he w []).1) e.widths

theorem process_item {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : Kernel.CoreMemScope} {f : Nat} {ps : List GenItem} {p : PProcess}
    (h : items child env sc f ps = .ok ()) :
    items child env sc f (.process p :: ps) = .ok () := by
  rw [items, item, Res.ok_bind, h] <;> simp

theorem no_items {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : Kernel.CoreMemScope} {f : Nat} : items child env sc f [] = .ok () := by
  rw [items]

macro "sv_override_eq" : tactic =>
  `(tactic| (try simp (disch := omega) only [Int.ofNat_eq_natCast, Int.tdiv_eq_ediv_of_nonneg,
        signed_canon, CombView.convertConst32, Nat.max_self, Bool.and_self]
             all_goals omega))

macro "sv_packed_decls" : tactic =>
  `(tactic| (
    intro pd hp
    refine packed_entry ?_ ?_ hp ?_
    · rfl
    -- Only the closed list of declaration names is decided here.
    · decide
    · revert hp pd
      repeat' refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
      all_goals try exact List.forall_mem_nil _
      all_goals
        refine ⟨_, _, _, rfl, rfl, fun ws tab => ⟨rfl, equal_labels rfl ?_⟩⟩
        sv_override_eq))


macro "sv_instance_geometry" : tactic =>
  `(tactic| (
    refine packed_point rfl rfl rfl rfl rfl rfl ?_ ?_
    · sv_packed_decls
    · intro ws
      repeat' (
        refine inst_cons (single_override rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl ?_) ?_ ?_
        · sv_override_eq
        · refine leaf rfl (packed_point rfl rfl rfl rfl rfl rfl ?_ ?_)
          · sv_packed_decls
          · intro w; exact no_items)
      exact no_items))

/-- Localparams in generated loops use the parameter evaluator registered
by CombViewTactic, which imports this module. -/
syntax "sv_packed_local_geometry " ident : tactic

open Lean Meta in
/-- A failed arithmetic subgoal is internal to the geometry search.
Keep the caller's context intact and let it report the missing check. -/
def tryGeometryProof? (check : Lean.Expr) (tac : Lean.TSyntax `tactic) :
    MetaM (Option Lean.Expr) := do
  let saved ← saveState
  try
    let ok := mkApp2 (mkConst ``LeanModels.Sv.Res.ok) (mkConst ``Unit) (mkConst ``Unit.unit)
    let pf ← mkFreshExprMVar (← mkEq check ok)
    let gs ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run pf.mvarId! do
      Lean.Elab.Term.withoutErrToSorry <| Lean.Elab.Tactic.withoutRecover <|
        Lean.Elab.Tactic.evalTactic tac)
    if gs.isEmpty then
      let pr ← instantiateMVars pf
      unless pr.hasMVar || pr.hasSorry do return some pr
  catch _ => pure ()
  saved.restore
  return none

open Lean Meta in
/-- Derive the point check on a packed int family from the in-scope range
bounds. A checked proof term is required before the guard can be removed. -/
def provePoint? (pd lib args check : Lean.Expr) : MetaM (Option Lean.Expr) := do
  unless args.isAppOfArity ``List.cons 3 && args.hasFVar do return none
  let some name := pd.constName? | return none
  let pdId := mkIdent name
  let derive : MetaM (Lean.TSyntax `tactic) := do
    if !lib.isAppOf ``List.nil then
      return ← `(tactic| sv_instance_geometry)
    return ← `(tactic| sv_packed_local_geometry $pdId:ident)
  tryGeometryProof? check (← derive)

end LeanModels.Sv.SemGeometry
