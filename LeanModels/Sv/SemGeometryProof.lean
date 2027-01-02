import LeanModels.Sv.SemGeometry
import LeanModels.Sv.CombParamComp

namespace LeanModels.Sv.SemGeometry
open CombView Gen2 Kernel

theorem exact_lt_expr {e : IEnv} {g : String} {rhs : PExpr} {i n : Int}
    (mode : e.int32 = true)
    (hc : constCalls (e.bindVal g i) (.binary .slt (.genvarRef g) rhs) true =
      .ok (.binary .slt (.genvarRef g) rhs))
    (h : EA (e.bindVal g i) rhs n) (hi : InR32 i) :
    evalConstInt (e.bindVal g i) (.binary .slt (.genvarRef g) rhs) =
      .ok (if i < n then 1 else 0) := by
  have hg : EA (e.bindVal g i) (.genvarRef g) i := by
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp [evalAt, convertConst32 hi]
  obtain ⟨⟨w, s⟩, ht, hv⟩ := EC.slt _ _ _ _ _ hg h
  have he : (e.bindVal g i).int32 = true := mode
  simp only [evalConstInt, he, hc, except_ok_bind,
    evalIntExact, evalIntExactRec, SymBinOp.intArith, Bool.and_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true]
  change evalSized _ _ = _
  rw [evalSized, ht]
  simp only [except_ok_bind, hv]
  rfl

theorem exact_ascending_expr {e : IEnv} {g : String} {rhs : PExpr} {n : Int}
    (mode : e.int32 = true)
    (hc : ∀ i, constCalls (e.bindVal g i) (.binary .slt (.genvarRef g) rhs) true =
      .ok (.binary .slt (.genvarRef g) rhs))
    (h : ∀ i, EA (e.bindVal g i) rhs n) (hn : InR32 n) :
    ∀ (k : Nat) (i : Int) (f : Nat), n - i = k → 0 ≤ i → k < f →
      genvarSeqExact e g (.binary .slt (.genvarRef g) rhs) 1 f i =
        .ok (intRange i k) := by
  intro k
  induction k with
  | zero =>
    intro i f hk hi hf
    cases f with
    | zero => omega
    | succ f =>
      have he := exact_lt_expr mode (hc i) (h i) (by unfold InR32 at *; omega)
      simp [genvarSeqExact, he, show ¬ i < n by omega, intRange]
  | succ k ih =>
    intro i f hk hi hf
    cases f with
    | zero => omega
    | succ f =>
      have he := exact_lt_expr mode (hc i) (h i) (by unfold InR32 at *; omega)
      have recEq := ih (i + 1) f (by omega) (by omega) (by omega)
      simp [genvarSeqExact, he, show i < n by omega, recEq, intRange]

theorem exact_ascending {e : IEnv} {g p : String} {n : Int}
    (mode : e.int32 = true) (h : ∀ i, IntB (e.bindVal g i) p n) (hn : InR32 n) :
    ∀ (k : Nat) (i : Int) (f : Nat), n - i = k → 0 ≤ i → k < f →
      genvarSeqExact e g (.binary .slt (.genvarRef g) (.paramRef p none)) 1 f i =
        .ok (intRange i k) := by
  exact exact_ascending_expr mode (fun _ => rfl) (fun i => EA.ref _ _ _ (h i) hn) hn

theorem ascending_loop {env : IEnv} {N : Nat} {g p : String}
    (mode : env.int32 = true) (h : ∀ i, IntB (env.bindVal g i) p (N : Int))
    (hn : (N : Int) < 2147483648) :
    genvarSeq env g (.binary .slt (.genvarRef g) (.paramRef p none)) 1
        (PDesign.surfaceFuel [(N : Int)]) 0 = .ok (intRange 0 N) ∧
    genvarSeqExact env g (.binary .slt (.genvarRef g) (.paramRef p none)) 1
        (PDesign.surfaceFuel [(N : Int)]) 0 = .ok (intRange 0 N) := by
  have hf : N < PDesign.surfaceFuel [(N : Int)] := by
    have := Nat.le_mul_self (N + 2)
    simp [PDesign.surfaceFuel]
    omega
  constructor
  · have hh := genvarSeq_ascending (env := env) (g := g) (e := .paramRef p none) (N := (N : Int))
      (fun i => isInt_paramRef_of_intVal (h i).intVal)
      (fun i => evalInt_paramRef_of_intVal (h i).intVal) (fuel := PDesign.surfaceFuel [(N : Int)]) 0
      (by simpa using hf)
    simpa using hh
  · exact exact_ascending mode h ⟨by omega, hn⟩ N 0 _ (by omega) (by omega) hf

/-- Keep the arithmetic goal separate from reduction of the evaluator. -/
theorem val_eq {a b : Int} {x : Except String Int} (h : x = .ok b) (he : b = a) :
    x = .ok a := he ▸ h

theorem ascending_from {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : CoreMemScope} {here : IEnv} (he : coreMemScopeEnv env sc = here)
    {a n : Int} {body rest : List GenItem} {g : String} {label : Option String} {rc : Option Nat}
    {f : Nat} {init rhs : PExpr}
    (mode : here.int32 = true) (h0 : evalInt here init = .ok a)
    (hx : evalConstInt here init = .ok a)
    (hc : ∀ i, constCalls (here.bindVal g i) (.binary .slt (.genvarRef g) rhs) true =
      .ok (.binary .slt (.genvarRef g) rhs))
    (hv : ∀ i, EA (here.bindVal g i) rhs n ∧ EU (here.bindVal g i) rhs n)
    (lo : 0 ≤ a) (ord : a ≤ n) (hi : n < 2147483648) (hf : (n-a).toNat < f)
    (hbody : ∀ i ∈ intRange a (n-a).toNat, items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f
      (.genFor label g init (.binary .slt (.genvarRef g) rhs)
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  have ha := genvarSeq_ascending (env := here) (g := g) (e := rhs) (N := n)
    (fun i => (hv i).2.1) (fun i => (hv i).2.2) (fuel := f) a hf
  have hb := exact_ascending_expr mode hc (fun i => (hv i).1) ⟨by omega, hi⟩
    (n-a).toNat a f (by omega) lo hf
  subst here
  exact loop_ok_from child env sc f body g init _ a rest _ label rc h0 hx ha hb hbody htail

theorem bound_ref {env : IEnv} {p g : String} {n i : Int}
    (hv : env.vals = []) (hs : env.stale = [])
    (hn : env.nvals.lookup p = some (n, 32, true)) (hne : (p == g) = false) :
    IntB (env.bindVal g i) p n := by
  refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp [IEnv.bindVal, hv, hs, hn, hne, List.lookup]

theorem offset {child : IEnv → PInst → Res Unit} {env : IEnv}
    {a n k : Int} {body rest : List GenItem} {g p q : String} {label : Option String} {rc : Option Nat}
    {f : Nat} (mode : env.int32 = true) (hv : env.vals = []) (hs : env.stale = [])
    (ha : env.nvals.lookup q = some (a, 32, true))
    (hn : env.nvals.lookup p = some (n, 32, true)) (hne : (p == g) = false)
    (bounds : 0 ≤ a ∧ a ≤ n+k ∧ n+k < 2147483648 ∧ (n+k-a).toNat < f ∧
      0 ≤ n ∧ 0 ≤ k)
    (hbody : ∀ i ∈ intRange a (n+k-a).toNat, items child env { genvars := [(g, i)] } f body = .ok ())
    (htail : items child env {} f rest = .ok ()) :
    items child env {} f
      (.genFor label g (.paramRef q none)
        (.binary .slt (.genvarRef g) (.binary (.m0 .add) (.paramRef p none) (.int k)))
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  obtain ⟨lo, ord, hi, hf, _, _⟩ := bounds
  have hq : IntB env q a := Or.inr ⟨by simp [hv], ha, by simp [hs]⟩
  refine ascending_from (here := env) rfl mode (EU.ref env q a hq).2 ?_ (fun _ => rfl) ?_ lo ord hi hf hbody htail
  · simp only [evalConstInt, constCalls, PExpr.elabConst, except_ok_bind, mode, ite_true]
    rw [evalIntExact_paramRef_of_intVal mode hq.intVal, canonInt32_of_range ⟨by omega, by omega⟩]
  · intro i
    have h := bound_ref (i := i) hv hs hn hne
    have hr := EU.ref _ _ _ h
    exact ⟨EA.add _ _ _ _ _ (EA.ref _ _ _ h ⟨by omega, by omega⟩)
        (EA.int _ _ ⟨by omega, by omega⟩) ⟨by omega, hi⟩,
      isInt_binary_of (by simp) hr.1 rfl, evalInt_add_of hr.1 rfl hr.2 rfl⟩

/-- Rewrite just the value of one lookup, leaving the rest of the environment opaque. -/
theorem lookup_exact {ns : List (String × Int × Nat × Bool)} {p : String} {x y : Int}
    (h : ns.lookup p = some (x, 32, true)) (hs : x = y) :
    ns.lookup p = some (y, 32, true) := hs ▸ h

/-- A loop count can come from an earlier localparam, independently of
the surface argument used to compute the available generate fuel. -/
theorem counted_of_binding {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : CoreMemScope} {here : IEnv} (he : coreMemScopeEnv env sc = here)
    {n : Int} {body rest : List GenItem} {g p : String} {label : Option String} {rc : Option Nat}
    {f : Nat} (mode : here.int32 = true) (hn : IntB here p n) (hne : (p == g) = false)
    (bounds : 0 ≤ n ∧ n < 2147483648 ∧ n.toNat < f)
    (hbody : ∀ i ∈ intRange 0 n.toNat, items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f
      (.genFor label g (.int 0) (.binary .slt (.genvarRef g) (.paramRef p none))
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  obtain ⟨lo, hi, hf⟩ := bounds
  refine ascending_from he mode (evalInt_int 0) ?_ (fun _ => rfl) ?_ (by omega) lo hi
    (by simpa using hf) ?_ htail
  · simp [evalConstInt, constCalls, PExpr.elabConst, mode, evalIntExact, evalIntExactRec, except_ok_bind]
  · intro i
    have h : IntB (here.bindVal g i) p n := by
      simpa only [IntB, IEnv.bindVal, List.lookup_cons, hne, Bool.false_eq_true, ite_false] using hn
    exact ⟨EA.ref _ _ _ h ⟨by omega, hi⟩, EU.ref _ _ _ h⟩
  · simpa using hbody

/-- An ascending loop bounded by a parameter minus a constant. -/
theorem shorter {child : IEnv → PInst → Res Unit} {env : IEnv}
    {n k : Int} {body rest : List GenItem} {g p : String} {label : Option String} {rc : Option Nat}
    {f : Nat} (mode : env.int32 = true) (hv : env.vals = []) (hs : env.stale = [])
    (hn : env.nvals.lookup p = some (n, 32, true)) (hne : (p == g) = false)
    (bounds : 0 ≤ k ∧ k ≤ n ∧ n < 2147483648 ∧ (n-k).toNat < f)
    (hbody : ∀ i ∈ intRange 0 (n-k).toNat, items child env { genvars := [(g, i)] } f body = .ok ())
    (htail : items child env {} f rest = .ok ()) :
    items child env {} f
      (.genFor label g (.int 0) (.binary .slt (.genvarRef g) (.binary (.m0 .sub) (.paramRef p none) (.int k)))
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  obtain ⟨lo, ord, hi, hf⟩ := bounds
  refine ascending_from (n := n-k) (here := env) rfl mode (evalInt_int 0) ?_ (fun _ => rfl) ?_
    (by omega) (by omega) (by omega) (by simpa using hf) ?_ htail
  · simp [evalConstInt, constCalls, PExpr.elabConst, mode, evalIntExact, evalIntExactRec, except_ok_bind]
  · intro i
    let h := bound_ref (i := i) hv hs hn hne
    have hr := EU.ref _ _ _ h
    exact ⟨EA.sub _ _ _ _ _ (EA.ref _ _ _ h ⟨by omega, hi⟩)
        (EA.int _ _ ⟨by omega, by omega⟩) ⟨by omega, by omega⟩,
      isInt_binary_of (by simp) hr.1 rfl, evalInt_sub_of hr.1 rfl hr.2 rfl⟩
  · simpa using hbody

/-- Evaluate names in the enclosing scope. Both the guard and loop
proofs below require a successful lookup for every name they use. -/
def scopeVal (e : IEnv) (n : String) := (e.intVal? n).getD 0

theorem guard_value {E : IEnv} {c : PExpr} {g : Guard} (hg : guardOf? c = some g)
    (hgv : ∀ n ∈ c.gvLeaves, E.vals.lookup n = some (scopeVal E n))
    (hpv : ∀ n ∈ c.pLeaves, E.intVal? n = some (scopeVal E n))
    (hst : c.mentionsAny E.stale = false)
    (hr : ∀ a ∈ g.rngs, (-2147483648 ≤ a.eval (scopeVal E) ∧ a.eval (scopeVal E) < 2147483648) ∧
        a.XOk (scopeVal E)) :
    evalGenGuard E c = .ok (if g.holds (scopeVal E) then 1 else 0) :=
  guard_eval hg hgv hpv (fun a h => (hr a h).1) (fun a h => (hr a h).2) hst

/-- The same affine operand must denote the same integer in both
the signed comparison and the unbounded loop evaluator. -/
theorem scoped_affine {env here : IEnv} {e : PExpr} {a : Aff} {rs : List Aff}
    (ho : opdAffs? e = some (a, rs)) (ha : affOf? e = some a)
    (hi : e.isIntExact env = true)
    (hgv : ∀ n ∈ e.gvLeaves, env.vals.lookup n = some (scopeVal here n))
    (hpv : ∀ n ∈ e.pLeaves, env.intVal? n = some (scopeVal here n))
    (hn : ∀ n ∈ a.names, env.intVal? n = some (scopeVal here n))
    (hx : a.XOk (scopeVal here))
    (hr : ∀ r ∈ rs, (-2147483648 ≤ r.eval (scopeVal here) ∧ r.eval (scopeVal here) < 2147483648) ∧
        r.XOk (scopeVal here)) :
    EA env e (a.eval (scopeVal here)) ∧ EU env e (a.eval (scopeVal here)) := by
  obtain ⟨hc, he⟩ := opd_eval e a rs ho hgv hpv (fun r h => (hr r h).1) (fun r h => (hr r h).2)
  have hu := affOf?_sound e a ha ⟨hn, hx⟩
  exact ⟨⟨hc, he, hi, hu.1⟩, hu⟩

theorem scoped_bound {env : IEnv} {g : String} {e : PExpr} {a : Aff} {rs : List Aff}
    (ho : opdAffs? e = some (a, rs)) (ha : affOf? e = some a)
    (hi : ∀ i, e.isIntExact (env.bindVal g i) = true)
    (hgv : ∀ i, ∀ n ∈ e.gvLeaves, (env.bindVal g i).vals.lookup n = some (scopeVal env n))
    (hpv : ∀ i, ∀ n ∈ e.pLeaves, (env.bindVal g i).intVal? n = some (scopeVal env n))
    (hn : ∀ i, ∀ n ∈ a.names, (env.bindVal g i).intVal? n = some (scopeVal env n))
    (hx : a.XOk (scopeVal env))
    (hr : ∀ r ∈ rs, (-2147483648 ≤ r.eval (scopeVal env) ∧ r.eval (scopeVal env) < 2147483648) ∧
        r.XOk (scopeVal env)) :
    ∀ i, EA (env.bindVal g i) e (a.eval (scopeVal env)) ∧ EU (env.bindVal g i) e (a.eval (scopeVal env)) :=
  fun i => scoped_affine ho ha (hi i) (hgv i) (hpv i) (hn i) hx hr

theorem scoped_start {env : IEnv} {c t f : PExpr} {a : Aff} {rs : List Aff}
    (ho : opdAffs? (.ternary c t f) = some (a, rs)) (ha : affOf? (.ternary c t f) = some a)
    (hi : PExpr.isIntExact env (.ternary c t f) = true)
    (hgv : ∀ n ∈ (PExpr.ternary c t f).gvLeaves, env.vals.lookup n = some (scopeVal env n))
    (hpv : ∀ n ∈ (PExpr.ternary c t f).pLeaves, env.intVal? n = some (scopeVal env n))
    (hn : ∀ n ∈ a.names, env.intVal? n = some (scopeVal env n))
    (hx : a.XOk (scopeVal env))
    (hr : ∀ r ∈ rs, (-2147483648 ≤ r.eval (scopeVal env) ∧ r.eval (scopeVal env) < 2147483648) ∧
        r.XOk (scopeVal env))
    (mode : env.int32 = true)
    (hc : constCalls env (.ternary c t f) true = .ok (.ternary c t f)) :
    evalInt env (.ternary c t f) = .ok (a.eval (scopeVal env)) ∧
    evalConstInt env (.ternary c t f) = .ok (a.eval (scopeVal env)) := by
  obtain ⟨he, hu⟩ := scoped_affine ho ha hi hgv hpv hn hx hr
  refine ⟨hu.2, ?_⟩
  simp only [evalConstInt, evalIntExact, mode, hc, Gen2.except_ok_bind, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  exact (EI.tern _ _ _ _ _ he).2.2

theorem close_binary {e : IEnv} {l r : PExpr} {op : SymBinOp}
    (hl : constCalls e l true = .ok l) (hr : constCalls e r true = .ok r) :
    constCalls e (.binary op l r) true = .ok (.binary op l r) := by
  unfold constCalls at *
  rw [PExpr.elabConst, hl, hr]
  rfl

/-- Recognized operands contain no constant calls. Neither value
elaboration nor type-only elaboration changes an unselected arm. -/
theorem operand_closed (env : IEnv) (e : PExpr) (a : Aff) (rs : List Aff)
    (h : opdAffs? e = some (a, rs)) :
    ∀ stub, PExpr.elabConst env true stub (constCallAt env.functions.length [] env) [] e = .ok e := by
  induction e using opdAffs?.induct generalizing a rs <;> intro stub <;> try rfl
  case case8 =>
    rename_i hf ht hr hl _ ihl ihr iht ihf
    rw [PExpr.elabConst, PExpr.elabConst, ihl _ _ hl stub]
    simp only [except_ok_bind, ihr _ _ hr, iht _ _ ht, ihf _ _ hf]
    split <;> rfl
  case case4 =>
    rename_i hr hl _ _ ihl ihr
    rw [PExpr.elabConst, ihl _ _ hl stub]
    simp only [except_ok_bind, ihr _ _ hr]
  case case5 =>
    rename_i hr hl _ _ _ ihl ihr
    rw [PExpr.elabConst, ihl _ _ hl stub]
    simp only [except_ok_bind, ihr _ _ hr]
  all_goals simp_all [opdAffs?] <;> grind

theorem close_operand {env : IEnv} {e : PExpr} {a : Aff} {rs : List Aff}
    (ho : opdAffs? e = some (a, rs)) : constCalls env e true = .ok e :=
  operand_closed env e a rs ho false

theorem start_value {env : IEnv} {e : PExpr} {v : Int}
    (mode : env.int32 = true) (hc : constCalls env e true = .ok e)
    (h : EI env e v ∧ EU env e v) :
    evalInt env e = .ok v ∧ evalConstInt env e = .ok v := by
  refine ⟨h.2.2, ?_⟩
  simp only [evalConstInt, evalIntExact, mode, hc, Gen2.except_ok_bind, ite_true]
  exact h.1.2.2

/-- A loop initializer evaluated before binding the genvar and as
the signed comparison operand after each binding. The same value
must be obtained even when the initializer uses enclosing genvars. -/
structure LoopValue (env : IEnv) (g : String) (e : PExpr) (v : Int) : Prop where
  closed : ∀ here, constCalls here e true = .ok e
  start : EI env e v ∧ EU env e v
  bound : ∀ i, EA (env.bindVal g i) e v ∧ EU (env.bindVal g i) e v

theorem LoopValue.choice {env : IEnv} {g : String} {c t f : PExpr} {a : Aff} {rs : List Aff}
    (ho : opdAffs? (.ternary c t f) = some (a, rs)) (ha : affOf? (.ternary c t f) = some a)
    (hi : PExpr.isIntExact env (.ternary c t f) = true)
    (hgv : ∀ n ∈ (PExpr.ternary c t f).gvLeaves, env.vals.lookup n = some (scopeVal env n))
    (hpv : ∀ n ∈ (PExpr.ternary c t f).pLeaves, env.intVal? n = some (scopeVal env n))
    (hn : ∀ n ∈ a.names, env.intVal? n = some (scopeVal env n))
    (hi' : ∀ i, PExpr.isIntExact (env.bindVal g i) (.ternary c t f) = true)
    (hgv' : ∀ i, ∀ n ∈ (PExpr.ternary c t f).gvLeaves, (env.bindVal g i).vals.lookup n = some (scopeVal env n))
    (hpv' : ∀ i, ∀ n ∈ (PExpr.ternary c t f).pLeaves, (env.bindVal g i).intVal? n = some (scopeVal env n))
    (hn' : ∀ i, ∀ n ∈ a.names, (env.bindVal g i).intVal? n = some (scopeVal env n))
    (hx : a.XOk (scopeVal env))
    (hr : ∀ r ∈ rs, (-2147483648 ≤ r.eval (scopeVal env) ∧ r.eval (scopeVal env) < 2147483648) ∧
        r.XOk (scopeVal env))
    : LoopValue env g (.ternary c t f) (a.eval (scopeVal env)) := by
  obtain ⟨he, hu⟩ := scoped_affine ho ha hi hgv hpv hn hx hr
  exact ⟨fun _ => close_operand ho, ⟨EI.tern _ _ _ _ _ he, hu⟩,
    scoped_bound ho ha hi' hgv' hpv' hn' hx hr⟩

theorem LoopValue.sub {env : IEnv} {g : String} {l r : PExpr} {a b : Int}
    (hl : LoopValue env g l a) (hr : LoopValue env g r b) (h : InR32 (a-b)) :
    LoopValue env g (.binary (.m0 .sub) l r) (a-b) := by
  have hu {here : IEnv} (x : EU here l a) (y : EU here r b) :
      EU here (.binary (.m0 .sub) l r) (a-b) :=
    ⟨isInt_binary_of (by simp) x.1 y.1, evalInt_sub_of x.1 y.1 x.2 y.2⟩
  exact ⟨fun here => close_binary (hl.closed here) (hr.closed here),
    ⟨EI.sub _ _ _ _ _ hl.start.1 hr.start.1 h, hu hl.start.2 hr.start.2⟩,
    fun i => ⟨EA.sub _ _ _ _ _ (hl.bound i).1 (hr.bound i).1 h, hu (hl.bound i).2 (hr.bound i).2⟩⟩

/-- A signed genvar need not start at zero. For a single iteration,
check the initial value and its successor, including the final test. -/
theorem one_iteration {env : IEnv} {g : String} {e : PExpr} {v : Int}
    (mode : env.int32 = true)
    (hc : ∀ i, constCalls (env.bindVal g i) e true = .ok e)
    (h : ∀ i, EA (env.bindVal g i) e v ∧ EU (env.bindVal g i) e v)
    (hr : InR32 v) (hs : InR32 (v+1))
    (fuel : Nat) (hf : 1 < fuel) :
    let test := PExpr.binary .slt (.genvarRef g) (.binary (.m0 .add) e (.int 1))
    genvarSeq env g test 1 fuel v = .ok [v] ∧
    genvarSeqExact env g test 1 fuel v = .ok [v] := by
  dsimp only
  constructor
  · have hu (i : Int) : EU (env.bindVal g i) (.binary (.m0 .add) e (.int 1)) (v+1) :=
      ⟨isInt_binary_of (by simp) (h i).2.1 rfl, evalInt_add_of (h i).2.1 rfl (h i).2.2 rfl⟩
    rw [genvarSeq_ascending (fun i => (hu i).1) (fun i => (hu i).2) v (by omega)]
    rw [show (v + 1 - v).toNat = 1 by omega]
    rfl
  · have ht (i : Int) (hi : InR32 i) := exact_lt_expr (g := g) (i := i) mode
      (close_binary rfl (close_binary (hc i) (op := .m0 .add) (r := .int 1) rfl))
      (EA.add _ _ _ _ _ (h i).1 (EA.int _ _ ⟨by omega, by omega⟩) hs) hi
    match fuel with
    | 0 | 1 => omega
    | _ + 2 => simp [genvarSeqExact, ht v hr, ht (v+1) hs, show v < v+1 by omega]

/-- A one-iteration loop with upper bound init+1. The value used for the
initializer is the value of the expression at both signed comparisons. -/
theorem single_init {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : Kernel.CoreMemScope} {here : IEnv} (he : Kernel.coreMemScopeEnv env sc = here)
    {v : Int} {body rest : List GenItem} {g : String} {label : Option String} {rc : Option Nat}
    {f : Nat} {e : PExpr}
    (mode : here.int32 = true) (val : LoopValue here g e v)
    (bounds : -2147483648 ≤ v ∧ v < 2147483647 ∧ 1 < f)
    (hbody : items child env { sc with genvars := (g, v) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f
      (.genFor label g e (.binary .slt (.genvarRef g) (.binary (.m0 .add) e (.int 1)))
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  obtain ⟨hl, hh, hf⟩ := bounds
  have h0 := start_value mode (val.closed here) val.start
  obtain ⟨ha, hb⟩ := one_iteration mode (fun _ => val.closed _) val.bound ⟨hl, by omega⟩ ⟨by omega, by omega⟩ f hf
  subst here
  refine loop_ok_from child env sc f body g e _ v rest _ label rc h0.1 h0.2 ha hb ?_ htail
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  exact hbody

/-- Abstract the selected value by a proved interval. The body then
needs no copy of the initializer or of its enclosing environment. -/
theorem single_between (lo hi : Int) {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : Kernel.CoreMemScope} {here : IEnv} (he : Kernel.coreMemScopeEnv env sc = here)
    {v : Int} {body rest : List GenItem} {g : String} {label : Option String} {rc : Option Nat}
    {f : Nat} {e : PExpr}
    (mode : here.int32 = true) (val : LoopValue here g e v)
    (bounds : -2147483648 ≤ lo ∧ hi < 2147483647 ∧ 1 < f)
    (range : lo ≤ v ∧ v ≤ hi)
    (hbody : ∀ i, lo ≤ i ∧ i ≤ hi → items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f
      (.genFor label g e (.binary .slt (.genvarRef g) (.binary (.m0 .add) e (.int 1)))
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  exact single_init he mode val (by omega) (hbody v range) htail

theorem LoopValue.convert {env : IEnv} {g : String} {e : PExpr} {v w : Int}
    (val : LoopValue env g e v) (h : v = w) : LoopValue env g e w := h ▸ val

theorem choice_loop {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : Kernel.CoreMemScope} {here : IEnv} (he : Kernel.coreMemScopeEnv env sc = here)
    {a n : Int} {body rest : List GenItem} {g : String} {label : Option String} {rc : Option Nat}
    {f : Nat} {init rhs : PExpr}
    (mode : here.int32 = true) (h0 : evalInt here init = .ok a ∧ evalConstInt here init = .ok a)
    (hc : ∀ i, constCalls (here.bindVal g i) rhs true = .ok rhs)
    (hv : ∀ i, EA (here.bindVal g i) rhs n ∧ EU (here.bindVal g i) rhs n)
    (bounds : 0 ≤ a ∧ a ≤ n ∧ n < 2147483648 ∧ (n-a).toNat < f)
    (hbody : ∀ i ∈ intRange a (n-a).toNat, items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f
      (.genFor label g init (.binary .slt (.genvarRef g) rhs)
        (.unary .inc (.genvarRef g)) rc body :: rest) = .ok () := by
  obtain ⟨lo, ord, hi, hf⟩ := bounds
  exact ascending_from he mode h0.1 h0.2 (fun i => close_binary rfl (hc i)) hv lo ord hi hf hbody htail

def constantInRange : Aff → Bool
  | ⟨[], c, [], []⟩ => decide (InR32 c)
  | _ => false

theorem constantInRange_ok (σ : String → Int) (a : Aff) (h : constantInRange a = true) :
    (-2147483648 ≤ a.eval σ ∧ a.eval σ < 2147483648) ∧ a.XOk σ := by
  unfold constantInRange at h
  split at h
  · have hh := of_decide_eq_true h
    simpa [Aff.eval, Aff.evalTerms, Aff.evalXs, Aff.evalQs, Aff.XOk, Aff.XOkL] using hh
  · contradiction

/-- Each operand is either a signed integer literal within range or
one of the checked affine expressions. -/
theorem reduced_ranges {σ : String → Int} {rs : List Aff} (pool : List Aff)
    (hc : rs.all (fun r => constantInRange r || pool.any (fun a => decide (r = a))) = true)
    (hp : ∀ a ∈ pool, (-2147483648 ≤ a.eval σ ∧ a.eval σ < 2147483648) ∧ a.XOk σ) :
    ∀ a ∈ rs, (-2147483648 ≤ a.eval σ ∧ a.eval σ < 2147483648) ∧ a.XOk σ := by
  intro a ha
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc a ha) with h | h
  · exact constantInRange_ok σ a h
  · obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    obtain rfl := of_decide_eq_true hab
    exact hp a hb

theorem pairFuel (W P : Nat) :
    PDesign.surfaceFuel [Int.ofNat W, Int.ofNat P] = fuelSq (W+P) + 4*(W+P) + 68 := by
  simp [PDesign.surfaceFuel, fuelSq, Nat.mul_add, Nat.add_mul]
  omega

theorem singleFuel (N : Nat) :
    PDesign.surfaceFuel [Int.ofNat N] = fuelSq N + 4*N + 68 := by
  simp [PDesign.surfaceFuel, fuelSq, Nat.mul_add, Nat.add_mul]
  omega

end LeanModels.Sv.SemGeometry
