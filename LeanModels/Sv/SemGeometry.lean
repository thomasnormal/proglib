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
private def instancePoint (lib : List PDesign) (env : IEnv) (i : PInst) :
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
private def item (child : IEnv → PInst → Res Unit) (env : IEnv) (scope : CoreMemScope)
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

private def items (child : IEnv → PInst → Res Unit) (env : IEnv) (scope : CoreMemScope)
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
