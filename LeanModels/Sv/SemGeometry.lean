import LeanModels.Sv.Gen2
import LeanModels.Sv.RangeGuard2
import LeanModels.Sv.Kernel.CoreMemExec

/-!
Scalar proof admission for declaration dimensions. IEEE 1800-2023 §§6.11,
7.4, 11.5.1 and 11.6–11.8 require the signed labels themselves. Equal bit
counts alone do not preserve which selections are in range.
-/

namespace LeanModels.Sv
namespace SemGeometry
open Kernel

private def requireValue {α : Type} : Except String α → Res α
  | .ok v => .ok v
  | .error msg => .unsupported msg

/-- Compare ordered pairs, including the direction and every inner stride.
Both evaluators must return a value for every dimension. -/
private def labels (env : IEnv) (name kind : String) (ds : List PDim) : Res (List (Int × Int)) := do
  let old ← requireValue (evalDims env ds)
  let exact ← requireValue (evalMemDims env ds)
  unless old == exact do
    .unsupported s!"decl '{name}' {kind} labels {old} differ from {exact} with signed int arithmetic"
  .ok old

/-- The type of a parameter, a localparam or an enum can itself have a
parameter-dependent range (§§6.19–6.20). Check it even when no signal
declaration repeats that range. -/
private def checkedType (env : IEnv) (name : String) (ty : PType) :
    Res (Nat × Option (List (Int × Int))) := do
  let w ← requireValue (ty.width env)
  let wx ← requireValue (ty.widthExact env)
  unless w == wx do
    .unsupported s!"decl '{name}' width {w} differs from {wx} with signed int arithmetic"
  match ty with
  | .packed ds _ => return (w, some (← labels env name "packed" ds))
  | _ => return (w, none)

private def checkBinding (env : IEnv) (name : String) (ty : Option PType) : Res Unit := do
  if let some t := ty then
    let _ ← checkedType env name t
    pure ()

/-- Thread widths in declaration order, as in buildDecls, for later $bits
queries (§20.6). No signed-int bound applies to the mathematical product.
Module declarations must also agree with the table actually used for
selects. dimTableFast omits a failed entry, including when a dimension
query could succeed only with a previously computed table (§20.7). -/
private def decl (generated : Bool) (env : IEnv) (pd : PDecl) : Res IEnv := do
  let (w, packed) ← checkedType env pd.name pd.type
  let _ ← labels env pd.name "unpacked" pd.unpackedDims
  let mut dims := env.dims
  if let some es := packed then
    if generated then
      dims := (pd.name, es) :: dims
    else unless dims.lookup pd.name == some es do
      .unsupported s!"decl '{pd.name}' packed labels unavailable or inconsistent in select table"
  .ok { env with widths := (pd.name, w) :: env.widths, dims }

/-- A child default may depend on earlier overrides (§§6.20.2, 23.2.2).
Both label evaluators would otherwise read the same value from atPoint,
even if an intermediate operation in the default overflowed. Check each
numeric initializer at its assignment width before binding the next one.
Only an untyped parameter takes the initializer's own type. -/
private def checkChildBindings (parent : IEnv) (inst : PInst) (child point : PDesign)
    (args : List Int) : Res Unit := do
  unless child.params.length == point.params.length && point.params.length == args.length do
    .unsupported s!"instance '{inst.name}' parameter arity"
  let env ← bindPackageEnums { int32 := true, functions := child.functions } child.enums
  let mut env ← bindPackageParams env child.packageParams
  for source in child.params, p in point.params, a in args do
    checkBinding env p.name p.type?
    let next ← bindParamsRes env [p] [a]
    unless p.isString || p.hasAggregateDefault env do
      let (scope, expr) ← match inst.params.lookup p.name with
        | some e => pure (parent, e)
        | none =>
          let some e := source.default? | .unsupported s!"parameter '{p.name}' has no default"
          pure (env, e)
      let some (actual, w, signed) := next.nvals.lookup p.name
        | .unsupported s!"parameter '{p.name}' has no numeric binding"
      let closed ← requireValue (constCalls scope expr true)
      let value ← requireValue (if source.type?.isNone then evalUntypedExact scope closed
                                else evalAssign scope w closed)
      -- The scalar child can consult an override while evaluating a
      -- later default, before the final parameter environment is built.
      -- Accept either the evaluated initializer or its assignment conversion.
      if (inst.params.lookup p.name).isSome && a != value && a != canonInt w signed value then
        .unsupported s!"instance '{inst.name}' override '{p.name}' differs at its declared width"
      unless actual == canonInt w signed value do
        .unsupported s!"instance '{inst.name}' parameter '{p.name}' differs at its declared width"
    env := next

/-- The hierarchy uses PInst.given in the parent and atPoint in the child.
Check the resulting bindings against the required expression contexts. -/
def instancePoint (lib : List PDesign) (env : IEnv) (i : PInst) :
    Res (PDesign × List Int) := do
  let some child := lib.find? (·.name == i.module)
    | .unsupported s!"instance '{i.name}' has no module '{i.module}'"
  let given ← requireValue (i.given env child)
  let (point, args) ← requireValue (child.atPoint given)
  checkChildBindings env i child point args
  .ok (point, args)

mutual
/-- Follow the active scopes only (§§27.4–27.5). The hierarchical expansion
uses evalInt up to the instance-free suffix, then the flat guard evaluator.
The exact decision must select the same arm. -/
def item (child : IEnv → PInst → Res Unit) (env : IEnv) (scope : CoreMemScope)
    (fuel : Nat) (hier : Bool) : GenItem → Res Unit
  | .genIf cond yes no => do
      let here := coreMemScopeEnv env scope
      let v ← requireValue (evalGenGuard here cond)
      if hier then
        let old ← requireValue (evalInt here cond)
        unless (old == 0) == (v == 0) do
          .unsupported "generate condition selects different arms"
      if v != 0 then items child env scope fuel yes else items child env scope fuel no
  | .genFor _ g init bound step _ body => do
      let here := coreMemScopeEnv env scope
      let i ← requireValue (evalInt here init)
      let ix ← requireValue (evalConstInt here init)
      unless i == ix do .unsupported s!"generate '{g}' initial values differ"
      let vs ← genvarSeqStep here g bound step fuel i
      let xs ← genvarSeqExactStep here g bound step fuel ix
      unless vs == xs do .unsupported s!"generate '{g}' iteration values differ"
      for v in vs do
        items child env { scope with genvars := (g, v) :: scope.genvars } fuel body
  | .inst i => child (coreMemScopeEnv env scope) i
  | .unsupported kind _ => .unsupported s!"unknown generate item {kind}"
  | .process _ | .elabSystemTask .. | .decl _ | .localParam _ => .ok ()

def items (child : IEnv → PInst → Res Unit) (env : IEnv) (scope : CoreMemScope)
    (fuel : Nat) : List GenItem → Res Unit
  | [] => .ok ()
  | .decl pd :: tail => do
      let next ← decl true (coreMemScopeEnv env scope) pd
      items child { env with widths := next.widths, dims := next.dims } scope fuel tail
  | .localParam p :: tail => do
      checkBinding (coreMemScopeEnv env scope) p.name p.type?
      let next ← coreMemBindLocalParam env scope p
      items child env next fuel tail
  | it :: tail => do
      let hier := match it with
        | .genIf .. => !GenItem.listInstFree (it :: tail)
        | _ => false
      item child env scope fuel hier it
      items child env scope fuel tail
end

/-- The hierarchy depth is the same bound as instantiateH. Exhaustion and
all binding failures refuse the point. -/
def check (lib : List PDesign) (fuel : Nat) : Nat → PDesign → List Int → Res Unit
  | 0, d, _ => .unsupported s!"cannot establish declaration geometry for recursive instance '{d.name}'"
  | depth + 1, d, args => do
      unless args.length == d.params.length do .unsupported s!"parameter arity for '{d.name}'"
      let env ← d.paramEnvH { int32 := true } args
      for (pkg, p) in d.packageParams do
        checkBinding env (pkg ++ "::" ++ p.name) p.type?
      for p in d.params do checkBinding env p.name p.type?
      for p in d.localParams do checkBinding env p.name p.type?
      for et in d.enums do checkBinding env et.name (some et.base)
      let scope ← d.decls.foldlM (decl false) env
      items (fun e i => do
        let (c, a) ← instancePoint lib e i
        check lib fuel depth c a) scope {} fuel d.generates

end SemGeometry

/-- Proof admission at this exact parameter point. A family needs this
equation at every point it claims, including non-default overrides. -/
def PDesign.semGeometry (d : PDesign) (lib : List PDesign) (args : List Int) : Res Unit :=
  match SemGeometry.check lib (PDesign.surfaceFuel args) (lib.length + 1) d args with
  | .ok () => .ok ()
  | .unsupported msg => .unsupported s!"int32 range: {msg}"
  | .timeout => .unsupported "int32 range: declaration geometry check timed out"

/-- Scalar .sem at the actual argument list. A failing point is a loud
design, including when either evaluator could not compute a dimension.
The thunk avoids building an invalid design before checking its labels. -/
def PDesign.guardSem (d : PDesign) (lib : List PDesign) (args : List Int)
    (build : Unit → Design2) : Design2 :=
  match d.semGeometry lib args with
  | .ok () => build ()
  | .unsupported msg => .errorDesign d.name msg
  | .timeout => .errorDesign d.name "int32 range: declaration geometry check timed out"

/-- A proof may expose the ordinary scalar implementation at any point
where it has established exact geometry. -/
theorem PDesign.guardSem_of_ok {d : PDesign} {lib : List PDesign} {args : List Int}
    (h : d.semGeometry lib args = .ok ()) (build : Unit → Design2) :
    d.guardSem lib args build = build () := by
  rw [PDesign.guardSem, h]

/-- Admission at a point always entails agreement there. -/
theorem PDesign.semGeometry_of_guardSem {d : PDesign} {lib : List PDesign} {args : List Int}
    {build : Unit → Design2} (h : (d.guardSem lib args build).firstLoud = none) :
    d.semGeometry lib args = .ok () := by
  unfold PDesign.guardSem at h
  cases hg : d.semGeometry lib args with
  | ok u => cases u; rfl
  | timeout | unsupported =>
    rw [hg] at h
    cases h

end LeanModels.Sv

namespace LeanModels.Sv.SemGeometry
open Gen2 Kernel

/-- Agreement of ordered labels entails agreement of widths, without
assuming that any dimension product fits signed 32-bit arithmetic. -/
theorem widths_of_labels (env : IEnv) (r : Option Nat) (ds : List PDim) (es : List (Int × Int))
    (h : evalDims env ds = .ok es) (hx : evalMemDims env ds = .ok es) :
    (PType.packed ds r).width env = .ok (memDimProduct es) ∧
    (PType.packed ds r).widthExact env = .ok (memDimProduct es) := by
  induction ds generalizing es with
  | nil =>
    cases h
    exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    rw [evalDims] at h
    obtain ⟨m, hm, h⟩ := exceptBind_ok2 h
    obtain ⟨l, hl, h⟩ := exceptBind_ok2 h
    obtain ⟨rest, he, h⟩ := exceptBind_ok2 h
    cases h
    rw [evalMemDims] at hx
    obtain ⟨p, hp, hx⟩ := exceptBind_ok2 hx
    obtain ⟨rest', he', hx⟩ := exceptBind_ok2 hx
    cases hx
    unfold evalMemDim at hp
    obtain ⟨m', hm', hp⟩ := exceptBind_ok2 hp
    obtain ⟨l', hl', hp⟩ := exceptBind_ok2 hp
    cases hp
    have := ih _ he he'
    constructor
    · rw [PType.width_packed_cons]
      simp [PDim.width, hm, hl, this.1, except_ok_bind, memDimProduct, MemShape.dimCount]
    · change (d.widthExact env >>= fun w => (PType.packed ds r).widthExact env >>= fun ws =>
        Except.ok (w * ws)) = _
      simp [PDim.widthExact, hm', hl', this.2, except_ok_bind, memDimProduct, MemShape.dimCount]

private theorem ret {α : Type} (x : α) : (pure x : Res α) = .ok x := rfl

/-- A packed declaration threads precisely the product of the checked dimensions. -/
theorem decl_packed {env : IEnv} {pd : PDecl} {ds : List PDim} {r : Option Nat}
    (ht : pd.type = .packed ds r) (hu : pd.unpackedDims = [])
    {es : List (Int × Int)} (h : evalDims env ds = .ok es) (hx : evalMemDims env ds = .ok es)
    (hd : env.dims.lookup pd.name = some es) :
    decl false env pd = .ok { env with widths := (pd.name, memDimProduct es) :: env.widths } := by
  obtain ⟨hw, hwx⟩ := widths_of_labels env r ds es h hx
  simp only [decl, checkedType, labels, ht, hu, hw, hwx, h, hx, hd, evalDims_nil, evalMemDims,
    requireValue, Res.ok_bind, ret, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]

/-- A generated instance is checked in the active scope. -/
theorem singleton_inst (child : IEnv → PInst → Res Unit) (env : IEnv)
    (s : CoreMemScope) (f : Nat) (i : PInst)
    (h : child (coreMemScopeEnv env s) i = .ok ()) :
    items child env s f [.inst i] = .ok () := by
  rw [items, item, h, Res.ok_bind, items] <;> simp

theorem processes (child : IEnv → PInst → Res Unit) (env : IEnv) (s : CoreMemScope) (f : Nat)
    (ps : List PProcess) :
    items child env s f (ps.map GenItem.process) = .ok () := by
  induction ps with
  | nil => rw [List.map_nil, items]
  | cons p ps ih => rw [List.map_cons, items, item, Res.ok_bind, ih] <;> simp

/-- In an instance-free suffix only the flat evaluator selects an arm.
Both arms are checked under the same enclosing genvar bindings. -/
theorem flat_cond {child : IEnv → PInst → Res Unit} {env : IEnv}
    {sc : CoreMemScope} {f : Nat} {c : PExpr} {yes no rest : List GenItem} {v : Int}
    (hf : GenItem.listInstFree (.genIf c yes no :: rest) = true)
    (hc : evalGenGuard (coreMemScopeEnv env sc) c = .ok v)
    (hy : items child env sc f yes = .ok ()) (hn : items child env sc f no = .ok ())
    (ht : items child env sc f rest = .ok ()) :
    items child env sc f (.genIf c yes no :: rest) = .ok () := by
  rw [items, item]
  simp [hf, hc, requireValue, Res.ok_bind, hy, hn, ht, ret]

/-- Check each reached genvar, including any instance bindings in its scope. -/
theorem loop_body (child : IEnv → PInst → Res Unit) (env : IEnv)
    (sc : CoreMemScope)
    (f : Nat) (body : List GenItem) (g : String) (vs : List Int)
    (hbody : ∀ i ∈ vs, items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ()) :
    (do for v in vs do
          items child env { sc with genvars := (g, v) :: sc.genvars } f body : Res Unit) = .ok () := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forIn_cons]
    simp only [hbody v (by simp), Res.ok_bind, ret]
    simpa only [ret] using ih (fun i hi => hbody i (List.mem_cons_of_mem _ hi))

/-- The two evaluators must agree on every iteration and each body must check. -/
theorem loop_ok_from (child : IEnv → PInst → Res Unit) (env : IEnv)
    (sc : CoreMemScope) (f : Nat)
    (body : List GenItem) (g : String) (init bound : PExpr) (a : Int) (rest : List GenItem) (vs : List Int)
    (label : Option String) (rc : Option Nat)
    (h0 : evalInt (coreMemScopeEnv env sc) init = .ok a) (hx : evalConstInt (coreMemScopeEnv env sc) init = .ok a)
    (ha : genvarSeq (coreMemScopeEnv env sc) g bound 1 f a = .ok vs)
    (hb : genvarSeqExact (coreMemScopeEnv env sc) g bound 1 f a = .ok vs)
    (hbody : ∀ i ∈ vs, items child env { sc with genvars := (g, i) :: sc.genvars } f body = .ok ())
    (htail : items child env sc f rest = .ok ()) :
    items child env sc f (.genFor label g init bound (.unary .inc (.genvarRef g)) rc
      body :: rest) = .ok () := by
  rw [items, item]
  simp only [h0, hx, requireValue, Res.ok_bind, genvarSeqStep, genvarSeqExactStep,
    beq_self_eq_true, ite_true, ret, ha, hb, htail]
  have hloop := loop_body child env sc f body g vs hbody
  simp only [ret] at hloop
  rw [hloop, Res.ok_bind]
  all_goals simp


theorem loop_ok_of_body (child : IEnv → PInst → Res Unit) (env : IEnv) (f : Nat)
    (body : List GenItem) (g : String) (bound : PExpr) (vs : List Int)
    (label : Option String) (rc : Option Nat)
    (hm : env.int32 = true)
    (ha : genvarSeq env g bound 1 f 0 = .ok vs)
    (hb : genvarSeqExact env g bound 1 f 0 = .ok vs)
    (hbody : ∀ i ∈ vs, items child env { genvars := [(g, i)] } f body = .ok ()) :
    items child env {} f [.genFor label g (.int 0) bound (.unary .inc (.genvarRef g)) rc
      body] = .ok () := by
  have hz : evalConstInt env (.int 0) = .ok 0 := by
    simp [evalConstInt, constCalls, PExpr.elabConst, hm, evalIntExact, evalIntExactRec, except_ok_bind]
  exact loop_ok_from child env {} f body g (.int 0) bound 0 [] vs label rc
    (evalInt_int 0) hz ha hb hbody (by rw [items])

/-- Process templates alone discharge the per-iteration premise. -/
theorem loop_ok (child : IEnv → PInst → Res Unit) (env : IEnv) (f : Nat)
    (ps : List PProcess) (g : String) (bound : PExpr) (vs : List Int)
    (label : Option String) (rc : Option Nat)
    (hm : env.int32 = true)
    (ha : genvarSeq env g bound 1 f 0 = .ok vs)
    (hb : genvarSeqExact env g bound 1 f 0 = .ok vs) :
    items child env {} f [.genFor label g (.int 0) bound (.unary .inc (.genvarRef g)) rc
      (ps.map GenItem.process)] = .ok () :=
  loop_ok_of_body child env f _ g bound vs label rc hm ha hb (fun _ _ => processes ..)

/-- Declarations independent of prior signal widths. The hypothesis ranges
over all such widths, so it remains valid at every step of the real fold. -/
theorem packed_fold (e : IEnv) (ds : List PDecl)
    (h : ∀ pd ∈ ds, ∀ ws, ∃ dims r es, pd.type = .packed dims r ∧ pd.unpackedDims = [] ∧
        evalDims { e with widths := ws } dims = .ok es ∧
        evalMemDims { e with widths := ws } dims = .ok es ∧ e.dims.lookup pd.name = some es) :
    ∀ ws, ∃ ws', ds.foldlM (decl false) { e with widths := ws } =
      .ok { e with widths := ws' } := by
  induction ds with
  | nil => intro ws; exact ⟨ws, rfl⟩
  | cons pd ds ih =>
    intro ws
    obtain ⟨dims, r, es, ht, hu, hl, hx, hd⟩ := h pd (by simp) ws
    rw [List.foldlM_cons, decl_packed ht hu hl hx hd, Res.ok_bind]
    exact ih (fun pd' h' => h pd' (List.mem_cons_of_mem _ h')) _

/-- Prove the point from the actual parameter environment, including
localparams. Check their types before using any declaration labels. -/
theorem packed_point {lib : List PDesign} {d : PDesign} {args : List Int} {e : IEnv}
    (henv : d.paramEnv2 args = .ok e) (ha : args.length = d.params.length)
    (hpackages : d.packageParams = []) (henums : d.enums = [])
    (hp : (do for p in d.params do checkBinding e p.name p.type? : Res Unit) = .ok ())
    (hl : (do for p in d.localParams do checkBinding e p.name p.type? : Res Unit) = .ok ())
    (h : ∀ pd ∈ d.decls, ∀ ws, ∃ dims r es, pd.type = .packed dims r ∧ pd.unpackedDims = [] ∧
        evalDims { e with widths := ws } dims = .ok es ∧
        evalMemDims { e with widths := ws } dims = .ok es ∧ e.dims.lookup pd.name = some es)
    (hg : ∀ ws, items (fun env i => do
        let (c, a) ← instancePoint lib env i
        check lib (PDesign.surfaceFuel args) lib.length c a)
      { e with widths := ws } {} (PDesign.surfaceFuel args) d.generates = .ok ()) :
    d.semGeometry lib args = .ok () := by
  obtain ⟨ws, hw⟩ := packed_fold e d.decls h e.widths
  change d.decls.foldlM (decl false) e = _ at hw
  change d.paramEnvH { int32 := true } args = _ at henv
  unfold PDesign.semGeometry
  suffices hh : check lib (PDesign.surfaceFuel args) (lib.length + 1) d args = .ok () by
    change (match check lib (PDesign.surfaceFuel args) (lib.length + 1) d args with
      | .ok () => Res.ok ()
      | .unsupported msg => .unsupported s!"int32 range: {msg}"
      | .timeout => .unsupported "int32 range: declaration geometry check timed out") = _
    rw [hh]
  rw [check]
  simp only [ret] at hp hl
  simp only [ha, hpackages, henums, henv, hw, hg, beq_self_eq_true, ite_true, ret,
    List.forIn_nil, Res.ok_bind, hp, hl]

/-- A module with one parameter. Use the existing parameter-stage proof,
then prove the ordered labels and the active generate items at that point. -/
theorem flat_of {lib : List PDesign} {d : PDesign} {n : Int} {e : IEnv} {p : PParam}
    (henv : d.paramEnv2 [n] = .ok e) (hp : d.params = [p])
    (hpackages : d.packageParams = []) (hlocals : d.localParams = []) (henums : d.enums = [])
    (hb : checkBinding e p.name p.type? = .ok ())
    (h : ∀ pd ∈ d.decls, ∀ ws, ∃ dims r es, pd.type = .packed dims r ∧ pd.unpackedDims = [] ∧
        evalDims { e with widths := ws } dims = .ok es ∧
        evalMemDims { e with widths := ws } dims = .ok es ∧ e.dims.lookup pd.name = some es)
    (hg : ∀ ws, items (fun env i => do
        let (c, a) ← instancePoint lib env i
        check lib (PDesign.surfaceFuel [n]) lib.length c a)
      { e with widths := ws } {} (PDesign.surfaceFuel [n]) d.generates = .ok ()) :
    d.semGeometry lib [n] = .ok () := by
  refine packed_point henv (by rw [hp]; rfl) hpackages henums ?_ ?_ h hg
  · simp only [hp, List.forIn_cons, List.forIn_nil, hb, Res.ok_bind, ret]
  · rw [hlocals]
    rfl

end LeanModels.Sv.SemGeometry

namespace LeanModels.Sv.SemGeometry

/-- At a single typed numeric override, show that the argument used by
the child and the assignment-context value agree. Every premise concerns
the actual binding stage at the given instance. -/
theorem single_override {lib : List PDesign} {env initial next : IEnv} {i : PInst}
    {d : PDesign} {p : PParam} {e : PExpr} {v u : Int} {w : Nat} {s : Bool}
    (hd : lib.find? (·.name == i.module) = some d)
    (hg : i.given env d = .ok [some v])
    (hp : d.atPoint [some v] = .ok (d, [v]))
    (hps : d.params = [p])
    (he : d.enums = []) (hk : d.packageParams = [])
    (hi : initial = { int32 := true, functions := d.functions })
    (hcheck : checkBinding initial p.name p.type? = .ok ())
    (hb : bindParamsRes initial [p] [v] = .ok next)
    (hs : p.isString = false) (ha : p.hasAggregateDefault initial = false)
    (hm : i.params.lookup p.name = some e)
    (hn : next.nvals.lookup p.name = some (canonInt w s v, w, s))
    (hc : constCalls env e true = .ok e)
    (ht : p.type?.isNone = false)
    (hx : evalAssign env w e = .ok u)
    (hv : v = u) :
    instancePoint lib env i = .ok (d, [v]) := by
  subst initial u
  unfold instancePoint
  simp only [hd]
  delta requireValue
  simp only [hg, hp, Res.ok_bind]
  delta checkChildBindings
  have hstream {α : Type} (a : α) : Std.Stream.next? (Std.toStream [a]) = some (a, Std.toStream ([] : List α)) := rfl
  simp only [hps, he, hk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self,
    ite_true, bindPackageEnums, bindPackageParams, Res.ok_bind, List.forIn_cons, List.forIn_nil,
    hstream, ret, hcheck, hb, hs, ha, Bool.or_self, Bool.false_eq_true, ite_false, hm, hn, hc, ht]
  delta requireValue
  simp only [hx, Res.ok_bind, bne_self_eq_false, Bool.and_false, Bool.false_and,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]

theorem inst_cons {lib : List PDesign} {depth fuel : Nat} {e : IEnv} {i : PInst}
    {rest : List GenItem} {d : PDesign} {args : List Int}
    (hi : instancePoint lib e i = .ok (d, args))
    (hchild : check lib fuel depth d args = .ok ())
    (htail : items (fun env j => do
        let (c, a) ← instancePoint lib env j
        check lib fuel depth c a) e {} fuel rest = .ok ()) :
    items (fun env j => do
        let (c, a) ← instancePoint lib env j
        check lib fuel depth c a) e {} fuel (.inst i :: rest) = .ok () := by
  have he : Kernel.coreMemScopeEnv e {} = e := by simp [Kernel.coreMemScopeEnv]
  rw [items, item]
  simp only [he, hi, Res.ok_bind, hchild, htail]
  all_goals simp

/-- Without generated items the declaration check is independent of the
enclosing instance library, depth and generate fuel. -/
theorem leaf {d : PDesign} {args : List Int} {lib : List PDesign} {fuel depth : Nat}
    (hgen : d.generates = []) (h : d.semGeometry [] args = .ok ()) :
    check lib fuel (depth + 1) d args = .ok () := by
  have hc : check [] (PDesign.surfaceFuel args) 1 d args = .ok () := by
    unfold PDesign.semGeometry at h
    cases he : check [] (PDesign.surfaceFuel args) (([] : List PDesign).length + 1) d args with
    | ok u => cases u; rfl
    | timeout | unsupported =>
      rw [he] at h
      cases h
  rw [check] at hc ⊢
  simp only [hgen, items] at hc ⊢
  exact hc
end LeanModels.Sv.SemGeometry
