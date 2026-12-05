import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqCycleObl

open LeanModels.Sv LeanModels.Sv.Kernel

namespace LeanModels.Sv.ProtoemuReq

def settleRawSkips : List CoreMemProc → Prop
  | [] => True
  | .edge _ :: rest | .comb _ :: rest | .event _ _ :: rest => settleRawSkips rest
  | _ :: _ => False

theorem settleRaw_skips_total
    {E : CoreMemDesign} {mv : MemV} {raw : SvState} {idx : Nat}
    {procs : List CoreMemProc} (hskip : settleRawSkips procs) :
    ∃ v, E.settleRaw mv raw idx procs = .ok v := by
  induction procs generalizing idx raw with
  | nil => exact ⟨raw, rfl⟩
  | cons p rest ih =>
      cases p with
      | edge e =>
          simp only [settleRawSkips] at hskip
          exact ih (idx := idx + 1) (raw := raw) hskip
      | comb body =>
          simp only [settleRawSkips] at hskip
          exact ih (idx := idx + 1) (raw := raw) hskip
      | event events body =>
          simp only [settleRawSkips] at hskip
          exact ih (idx := idx + 1) (raw := raw) hskip
      | primitive op target inputs =>
          simp only [settleRawSkips] at hskip
      | initial body =>
          simp only [settleRawSkips] at hskip
      | implicit body =>
          simp only [settleRawSkips] at hskip
      | latch body =>
          simp only [settleRawSkips] at hskip
      | assign target value =>
          simp only [settleRawSkips] at hskip
      | unsupported kind text =>
          simp only [settleRawSkips] at hskip

theorem scalar_view_lookup_of_resolve
    {E : CoreMemDesign} {st : CoreMemState} {name : String} {x : VarId}
    (hresolve : E.scalar.resolve name = some x) :
    SvState.lookup (E.scalar.view st.scalar) name = some (st.scalar x).bits := by
  rw [Elab.lookup_view, hresolve]
  rfl

theorem evalIdxV_ident_total
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {view : SvState} {mv : MemV} {name : String} {value : LVec}
    (hlookup : SvState.lookup view name = some value) :
    ∃ iv, E.evalIdxV env elems view mv (.ident name) = .ok iv := by
  refine ⟨value, ?_⟩
  simp [CoreMemDesign.evalIdxV, evalInt, CoreMemDesign.evalV,
    CoreMemDesign.evalScalarV, CoreMemDesign.widthsOf,
    evalPure2_ident_of_lookup hlookup]

theorem evalIdxV_ident_of_resolve
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {name : String} {x : VarId}
    (hresolve : E.scalar.resolve name = some x) :
    ∃ iv, E.evalIdxV env elems (E.scalar.view st.scalar)
      (E.memOf st.memory) (.ident name) = .ok iv := by
  exact evalIdxV_ident_total (scalar_view_lookup_of_resolve (E := E) (st := st) hresolve)

theorem evalV_of_evalExprLocals_ok
    {E : CoreMemDesign} {st : CoreMemState} {env : IEnv}
    {ctx : Option Nat} {e : PExpr} {value : LVec}
    (hmc : E.MemCoherent st.memory)
    (hfunction : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasFunctionCall e = false)
    (hok : E.evalExprLocals env E.elems st ctx [] e = .ok value) :
    E.evalV env E.elems (E.scalar.view st.scalar) (E.memOf st.memory) ctx e =
      .ok value := by
  rw [← CoreMemDesign.evalExprLocals_eq_evalV hmc env E.elems ctx e hfunction]
  exact hok

theorem evalV_arrayElem_total
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {view : SvState} {mv : MemV} {ctx : Option Nat}
    {name : String} {index : PExpr} {md : CoreMemDecl}
    (hmd : E.memDecl? name = some md)
    {iv : LVec} (hidx : E.evalIdxV env elems view mv index = .ok iv) :
    ∃ v, E.evalV env elems view mv ctx (.arrayElem name [index]) = .ok v := by
  simp [CoreMemDesign.evalV, hmd, hidx]

theorem evalV_arrayElem_of_resolve
    {E : CoreMemDesign} {env : IEnv} {elems : List (String × Nat)}
    {st : CoreMemState} {ctx : Option Nat} {name indexName : String} {x : VarId}
    {md : CoreMemDecl} (hmd : E.memDecl? name = some md)
    (hresolve : E.scalar.resolve indexName = some x) :
    ∃ v, E.evalV env elems (E.scalar.view st.scalar) (E.memOf st.memory)
      ctx (.arrayElem name [.ident indexName]) = .ok v := by
  obtain ⟨iv, hidx⟩ :=
    evalIdxV_ident_of_resolve
      (E := E) (env := env) (elems := elems) (st := st)
      (name := indexName) (x := x) hresolve
  exact evalV_arrayElem_total
    (E := E) (env := env) (elems := elems)
    (view := E.scalar.view st.scalar) (mv := E.memOf st.memory)
    (ctx := ctx) hmd hidx

theorem settleRaw_arrayElem_cons_of_evalV
    {E : CoreMemDesign} {mv : MemV} {raw : SvState}
    {target memory : String} {index : PExpr} {width : Nat} {value : LVec}
    {rest : List CoreMemProc}
    (hproc : E.processes.toList =
      .assign (.ident target) (.arrayElem memory [index]) :: rest)
    (hwidth : E.scalarWidth? target = some width)
    (heval : E.evalV E.env E.elems (E.matV raw) mv (some width)
      (.arrayElem memory [index]) = .ok value)
    (hrest : ∀ (r : SvState) (idx : Nat),
      ∃ v, E.settleRaw mv r idx rest = .ok v) :
    ∃ v, E.settleRaw mv raw 0 E.processes.toList = .ok v := by
  obtain ⟨v, hv⟩ := hrest (SvState.set raw target value) 1
  have hmem : LeanModels.Sv.Kernel.LeanModels.Sv.PExpr.hasMemoryRead (.arrayElem memory [index]) = true := by
    rfl
  refine ⟨v, ?_⟩
  rw [hproc]
  simp only [CoreMemDesign.settleRaw, hmem, Bool.true_or, hwidth,
    ↓reduceIte, Res.bind_eq_ok]
  exact ⟨value, heval, hv⟩

theorem settleRaw_arrayElem_cons_total
    {E : CoreMemDesign} {mv : MemV} {raw : SvState}
    {target memory : String} {index : PExpr} {width : Nat}
    {md : CoreMemDecl} {rest : List CoreMemProc}
    (hproc : E.processes.toList =
      .assign (.ident target) (.arrayElem memory [index]) :: rest)
    (hwidth : E.scalarWidth? target = some width)
    (hmd : E.memDecl? memory = some md)
    (hidx : ∃ iv, E.evalIdxV E.env E.elems (E.matV raw) mv index = .ok iv)
    (hrest : ∀ (r : SvState) (idx : Nat),
      ∃ v, E.settleRaw mv r idx rest = .ok v) :
    ∃ v, E.settleRaw mv raw 0 E.processes.toList = .ok v := by
  obtain ⟨iv, hiv⟩ := hidx
  obtain ⟨value, heval⟩ := evalV_arrayElem_total
    (E := E) (env := E.env) (elems := E.elems) (view := E.matV raw)
    (mv := mv) (ctx := some width) hmd hiv
  exact settleRaw_arrayElem_cons_of_evalV hproc hwidth heval hrest

theorem settleV_total_of_settleRaw_total
    {E : CoreMemDesign} {mv : MemV} {raw : SvState}
    (hraw : ∃ r, E.settleRaw mv raw 0 E.processes.toList = .ok r) :
    ∃ v, E.settleV mv raw = .ok v := by
  obtain ⟨r, hr⟩ := hraw
  refine ⟨E.matV r, ?_⟩
  simp [CoreMemDesign.settleV, hr]

theorem slotV_total_of_components
    {E : CoreMemDesign} {v entry : SvState} {mem : MemV}
    (hp0 : ∃ p0, E.settleV mem (applyInputs2 E.scalar.toDesign2 entry v) = .ok p0)
    (hp : ∀ p0, ∃ p, E.settleV mem p0 = .ok p)
    (hr : ∀ p, ∃ r : ExecV,
      E.edgesV v p p mem E.processes.toList = .ok r)
    (hs1 : ∀ r : ExecV, ∃ s, E.settleV (commitMemV mem r.2.2)
      (commitNba2 r.1 r.2.1) = .ok s)
    (hs2 : ∀ r : ExecV, ∀ s, ∃ t,
      E.settleV (commitMemV mem r.2.2) s = .ok t) :
    ∃ out, E.slotV v mem entry = .ok out := by
  obtain ⟨p0, hp0⟩ := hp0
  obtain ⟨p, hp⟩ := hp p0
  obtain ⟨r, hr⟩ := hr p
  obtain ⟨s1, hs1⟩ := hs1 r
  obtain ⟨s2, hs2⟩ := hs2 r s1
  refine ⟨(s2, commitMemV mem r.2.2), ?_⟩
  simp [CoreMemDesign.slotV, hp0, hp, hr, hs1, hs2]

theorem cycleMV_total_of_slots
    {E : CoreMemDesign} {clk : String} {σ : SvState × MemV} {data : SvState}
    (hpre : ∃ pre, E.slotV σ.1 σ.2 (lowEntry clk data) = .ok pre)
    (hpost : ∀ (pre : SvState × MemV),
      ∃ post, E.slotV pre.1 pre.2 (highEntry clk) = .ok post) :
    ∃ pp, E.cycleMV clk σ data = .ok pp := by
  obtain ⟨pre, hpre⟩ := hpre
  obtain ⟨post, hpost⟩ := hpost pre
  refine ⟨(pre, post), ?_⟩
  simpa [CoreMemDesign.cycleMV, CoreMemDesign.dataV, CoreMemDesign.tick,
    Instant.rise_row] using
    And.intro hpre hpost

end LeanModels.Sv.ProtoemuReq
