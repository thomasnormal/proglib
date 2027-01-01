import LeanModels.Sv.Kernel.CoreMemExec
import LeanModels.Sv.Hier2

/-!
# One source-shaped memory hierarchy in canonical E

Module elaboration follows the parser's `PDesign`/`PInst` nodes and the
IEEE 1800-2023 §23.3.3 port-connection rule. A one-child source-shaped
hierarchy is merged into one `CoreMemDesign` while retaining declaration
identities, unpacked dimensions, loop bodies, and NBA timing. The executor is
the existing canonical `MemState`/`MemNbaQueue` route; no MemE adapter,
Design2 lowering, cell expansion, or second memory store is introduced.
-/
namespace LeanModels.Sv.Kernel
open LeanModels.Sv
set_option autoImplicit false

/-- IEEE 1800-2023 §§13.4 and 23.9. Only the top function table survives
the hierarchy merge. A child call cannot look up a same-named function
there. Keep the refusal on the expression reached in the selected instance. -/
private def childCallRefusal (name : String) : PExpr :=
  .unsupported "CallExpression:user-function"
    s!"child function '{name}' requires its own declaration scope (IEEE 1800-2023 §23.9)"

mutual
private def hExpr (pfx : String) : PExpr → PExpr
  | .ident n => .ident (pfx ++ n)
  | .arrayElem n is => .arrayElem (pfx ++ n) (is.map (hExpr pfx))
  | .arrayPart n is m a b => .arrayPart (pfx ++ n) (is.map (hExpr pfx)) m (hExpr pfx a) (hExpr pfx b)
  | .bitSel a b => .bitSel (hExpr pfx a) (hExpr pfx b)
  | .partSel a b c => .partSel (hExpr pfx a) (hExpr pfx b) (hExpr pfx c)
  | .unary o a => .unary o (hExpr pfx a)
  | .binary o a b => .binary o (hExpr pfx a) (hExpr pfx b)
  | .ternary a b c => .ternary (hExpr pfx a) (hExpr pfx b) (hExpr pfx c)
  | .concat xs => .concat (xs.map (hExpr pfx))
  | .resize w a => .resize w (hExpr pfx a)
  | .signedResize w a => .signedResize w (hExpr pfx a)
  | .squash2 w a => .squash2 w (hExpr pfx a)
  | .sysCall f a => .sysCall f (hExpr pfx a)
  | .typeBits n w => .typeBits n w
  | .reduce o a => .reduce o (hExpr pfx a)
  | .cast s a => .cast s (hExpr pfx a)
  | .repl n a => .repl (hExpr pfx n) (hExpr pfx a)
  | .functionCall n xs =>
      -- A direct child port actual belongs to the top scope. Size casts
      -- have no function declaration, but their operands still need scope.
      if pfx.isEmpty || n == sizeCastName then .functionCall n (xs.map (hExpr pfx))
      else childCallRefusal n
  | .aggregateMember n path =>
      .aggregateMember (pfx ++ n)
        (hExprPath pfx path)
  | .packageAggElem pkg n index => .packageAggElem pkg n (hExpr pfx index)
  | e@(.paramRef ..) | e@(.genvarRef ..) | e@(.enumRef ..)
  | e@(.int ..) | e@(.fill ..) | e@(.lit ..) | e@(.unsupported ..) => e

private def hExprPath (pfx : String) : List (Option String × Option PExpr) →
    List (Option String × Option PExpr)
  | [] => []
  | (field, index) :: rest =>
      (field, hExprOpt pfx index) :: hExprPath pfx rest

private def hExprOpt (pfx : String) : Option PExpr → Option PExpr
  | none => none
  | some e => some (hExpr pfx e)
end

#guard hExpr "" (.functionCall "f" [.ident "a"]) == .functionCall "f" [.ident "a"]
#guard hExpr "u." (.functionCall sizeCastName [.int 3, .ident "a"]) ==
  .functionCall sizeCastName [.int 3, .ident "u.a"]
#guard hExpr "u." (.functionCall sizeCastName [.int 3, .functionCall "f" []]) ==
  .functionCall sizeCastName [.int 3, childCallRefusal "f"]

private def aggregateIndexRenameProbe : PExpr :=
  hExpr "u." (.aggregateMember "state"
    [(some "value", none), (none, some (.ident "sel_i"))])

#guard aggregateIndexRenameProbe ==
  .aggregateMember "u.state"
    [(some "value", none), (none, some (.ident "u.sel_i"))]

/-! A child is elaborated at its own parameter point before the hierarchy
merger hoists its source nodes into the parent's canonical memory design.
The merged design has only the parent's environment, so retain the parser's
nodes and replace the child's already-bound parameter/localparam references
with their concrete values (IEEE 1800-2023 §§6.20.2, 23.3.3). This is
elaboration substitution, not a semantic lowering: process and declaration
constructors remain the same nodes. -/

mutual
private def hParamExpr (vals : List (String × PExpr)) : PExpr → PExpr
  | .paramRef n none =>
      match vals.lookup n with
      | some v => v
      | none => .paramRef n none
  | .genvarRef n =>
      match vals.lookup n with
      | some v => v
      | none => .genvarRef n
  | .unary op a => .unary op (hParamExpr vals a)
  | .binary op a b => .binary op (hParamExpr vals a) (hParamExpr vals b)
  | .ternary c a b => .ternary (hParamExpr vals c) (hParamExpr vals a) (hParamExpr vals b)
  | .concat xs => .concat (xs.map (hParamExpr vals))
  | .resize w a => .resize w (hParamExpr vals a)
  | .signedResize w a => .signedResize w (hParamExpr vals a)
  | .squash2 w a => .squash2 w (hParamExpr vals a)
  | .sysCall f a => .sysCall f (hParamExpr vals a)
  | .bitSel a b => .bitSel (hParamExpr vals a) (hParamExpr vals b)
  | .partSel a b c => .partSel (hParamExpr vals a) (hParamExpr vals b) (hParamExpr vals c)
  | .repl a b => .repl (hParamExpr vals a) (hParamExpr vals b)
  | .reduce op a => .reduce op (hParamExpr vals a)
  | .cast s a => .cast s (hParamExpr vals a)
  | .arrayElem n xs => .arrayElem n (xs.map (hParamExpr vals))
  | .arrayPart n xs mode a b =>
      .arrayPart n (xs.map (hParamExpr vals)) mode (hParamExpr vals a) (hParamExpr vals b)
  | .functionCall n xs => .functionCall n (xs.map (hParamExpr vals))
  | .aggregateMember n path => .aggregateMember n (hParamPath vals path)
  | .packageAggElem pkg n index => .packageAggElem pkg n (hParamExpr vals index)
  | e => e

private def hParamPath (vals : List (String × PExpr)) : List (Option String × Option PExpr) →
    List (Option String × Option PExpr)
  | [] => []
  | (field, ix) :: rest => (field, hParamOpt vals ix) :: hParamPath vals rest

private def hParamOpt (vals : List (String × PExpr)) : Option PExpr → Option PExpr
  | none => none
  | some e => some (hParamExpr vals e)
end

private def aggregateIndexParamProbe : PExpr :=
  hParamExpr [("P", .int 3)] (.aggregateMember "state"
    [(some "value", none), (none, some (.paramRef "P" none))])

#guard aggregateIndexParamProbe ==
  .aggregateMember "state"
    [(some "value", none), (none, some (.int 3))]

private def hParamDim (vals : List (String × PExpr)) (d : PDim) : PDim :=
  { msb := hParamExpr vals d.msb, lsb := hParamExpr vals d.lsb }

private def hParamType (vals : List (String × PExpr)) : PType → PType
  | .packed dims resolved => .packed (dims.map (hParamDim vals)) resolved
  | ty => ty

private def hParamDecl (vals : List (String × PExpr)) (d : PDecl) : PDecl :=
  { d with type := hParamType vals d.type, unpackedDims := d.unpackedDims.map (hParamDim vals), init := d.init.map (hParamExpr vals) }

mutual
private def hParamLhs (vals : List (String × PExpr)) : PLhs → PLhs
  | .bitSel n i => .bitSel n (hParamExpr vals i)
  | .partSel n a b => .partSel n (hParamExpr vals a) (hParamExpr vals b)
  | .concat xs => .concat (hParamLhsList vals xs)
  | .arrayElem n xs => .arrayElem n (xs.map (hParamExpr vals))
  | .arrayBitSel n xs bit =>
      .arrayBitSel n (xs.map (hParamExpr vals)) (hParamExpr vals bit)
  | .arrayPart n xs mode a b =>
      .arrayPart n (xs.map (hParamExpr vals)) mode (hParamExpr vals a) (hParamExpr vals b)
  | .aggregateMember n path =>
      .aggregateMember n (path.map fun (field, ix) => (field, ix.map (hParamExpr vals)))
  | l => l
termination_by structural lhs => lhs

private def hParamLhsList (vals : List (String × PExpr)) : List PLhs → List PLhs
  | [] => []
  | x :: xs => hParamLhs vals x :: hParamLhsList vals xs
termination_by structural xs => xs
end

mutual
private def hParamStmt (vals : List (String × PExpr)) : PStmt → PStmt
  | .localDecl n w init => .localDecl n w (init.map (hParamExpr vals))
  | .automaticDecl n w init => .automaticDecl n w (init.map (hParamExpr vals))
  | .blockingAssign n e => .blockingAssign n (hParamExpr vals e)
  | .nbaAssign n e => .nbaAssign n (hParamExpr vals e)
  | .ifStmt c a b => .ifStmt (hParamExpr vals c) (hParamStmt vals a) (hParamOptStmt vals b)
  | .block xs => .block (hParamStmtList vals xs)
  | .forLoop i a c s b => .forLoop i (hParamExpr vals a) (hParamExpr vals c)
      (hParamExpr vals s) (hParamStmt vals b)
  | .blockingAssignL l e => .blockingAssignL (hParamLhs vals l) (hParamExpr vals e)
  | .nbaAssignL l e => .nbaAssignL (hParamLhs vals l) (hParamExpr vals e)
  | .caseStmt e xs d m c =>
      .caseStmt (hParamExpr vals e) (hParamCaseList vals xs)
        (hParamOptStmt vals d) m c
  | s@(.unsupported ..) => s

private def hParamOptStmt (vals : List (String × PExpr)) : Option PStmt → Option PStmt
  | none => none
  | some s => some (hParamStmt vals s)

private def hParamStmtList (vals : List (String × PExpr)) : List PStmt → List PStmt
  | [] => []
  | s :: rest => hParamStmt vals s :: hParamStmtList vals rest

private def hParamCaseList (vals : List (String × PExpr)) :
    List (List PExpr × PStmt) → List (List PExpr × PStmt)
  | [] => []
  | (ps, b) :: rest =>
      (ps.map (hParamExpr vals), hParamStmt vals b) :: hParamCaseList vals rest
end

private def hParamProcess (vals : List (String × PExpr)) : PProcess → PProcess
  | .alwaysFF c b => .alwaysFF c (hParamStmt vals b)
  | .alwaysFFNegedge c b => .alwaysFFNegedge c (hParamStmt vals b)
  | .alwaysPlain c b => .alwaysPlain c (hParamStmt vals b)
  | .alwaysComb b => .alwaysComb (hParamStmt vals b)
  | .alwaysLatch b => .alwaysLatch (hParamStmt vals b)
  | .alwaysImplicit b => .alwaysImplicit (hParamStmt vals b)
  | .alwaysEvent events b => .alwaysEvent events (hParamStmt vals b)
  | .assign n e => .assign n (hParamExpr vals e)
  | .assignL l e => .assignL (hParamLhs vals l) (hParamExpr vals e)
  | .alwaysFFR c r b hi => .alwaysFFR c r (hParamStmt vals b) hi
  | .initial b => .initial (hParamStmt vals b)
  | p@(.unsupported ..) => p

private def hParamConn (vals : List (String × PExpr)) : PConn → PConn
  | .input p a net => .input p (a.map (hParamExpr vals)) net
  | .output p a => .output p (a.map (hParamLhs vals))
  | .inout p a => .inout p (a.map (hParamExpr vals))
  | c@(.unsupported ..) => c

private def hParamInst (vals : List (String × PExpr)) (i : PInst) : PInst :=
  { i with params := i.params.map (fun (n, e) => (n, hParamExpr vals e)), conns := i.conns.map (hParamConn vals) }

mutual
private def hParamGen (vals : List (String × PExpr)) : GenItem → GenItem
  | .process p => .process (hParamProcess vals p)
  | .decl d => .decl (hParamDecl vals d)
  | .localParam p =>
      -- §23.9 selects the innermost declaration. The hierarchy pass
      -- still substitutes module values throughout this block. Refuse
      -- a collision in the selected branch before evaluating its tail.
      if (vals.lookup p.name).isSome then
        .unsupported "GenerateDecl:LocalParam"
          s!"generate-local '{p.name}' shadows a module parameter in the hierarchy (IEEE 1800-2023 §23.9)"
      else .localParam { p with expr := hParamExpr vals p.expr }
  | .genFor label g init bound step count body =>
      -- A loop index introduces an implicit localparam (§27.4).
      if (vals.lookup g).isSome then
        .unsupported "GenerateDecl:LocalParam"
          s!"genvar '{g}' shadows a module parameter in the hierarchy (IEEE 1800-2023 §§23.9 and 27.4)"
      else .genFor label g (hParamExpr vals init) (hParamExpr vals bound)
        (hParamExpr vals step) count (hParamGenList vals body)
  | .genIf cond yes no => .genIf (hParamExpr vals cond)
      (hParamGenList vals yes) (hParamGenList vals no)
  | .unsupported k t => .unsupported k t
  | .elabSystemTask n path => .elabSystemTask n path
  | .inst i => .inst (hParamInst vals i)

private def hParamGenList (vals : List (String × PExpr)) : List GenItem → List GenItem
  | [] => []
  | x :: xs => hParamGen vals x :: hParamGenList vals xs
end

private def hParamFunction (vals : List (String × PExpr)) (f : PFunction) : PFunction :=
  { f with formals := f.formals.map (hParamDecl vals), returnType := hParamType vals f.returnType, body := f.body.map (hParamExpr vals) }

private def hParamEnum (vals : List (String × PExpr)) (e : PEnumType) : PEnumType :=
  { e with base := hParamType vals e.base }

private def hParamDesign (vals : List (String × PExpr)) (d : PDesign) : PDesign :=
  { d with params := [], localParams := [], enums := d.enums.map (hParamEnum vals), decls := d.decls.map (hParamDecl vals), functions := d.functions.map (hParamFunction vals), processes := d.processes.map (hParamProcess vals), generates := d.generates.map (hParamGen vals) }

/-! Slang's source-shaped fixed unpacked declarations arrive in the envelope as
one declaration per cell, with `flatBase`/`flatIndex` retaining the source
identity.  Reconstitute that declaration before a child is merged into the
canonical hierarchy design.  This is the same `PDecl` shape consumed by
`MemState.ofShapes`; the flattened cells are metadata, not a second store
(IEEE 1800-2023 §§7.4.5, 7.4.6). -/
private def restoreFlatMemDecls (decls : List PDecl) : List PDecl :=
  let bases := decls.foldl (fun acc pd =>
    match pd.flatBase with
    | some base => if acc.contains base then acc else acc ++ [base]
    | none => acc) []
  let restored := bases.filterMap fun base =>
    match decls.find? (fun pd => pd.flatBase == some base) with
    | none => none
    | some firstDecl =>
        let cells := decls.filter (fun pd => pd.flatBase == some base)
        let first := firstDecl.flatIndex.getD 0
        let last := (cells.getLast?.bind (·.flatIndex)).getD first
        some { firstDecl with
          name := base
          unpackedDims := [{ msb := .int first, lsb := .int last }]
          flatBase := none
          flatIndex := none }
  decls.filter (fun pd => pd.flatBase.isNone) ++ restored

/-- The width and signedness of a parameter survive elaboration into a
child process or port connection (§§6.20.2, 11.6). A stale binding was
typed differently by Slang and must still refuse a value-position read. -/
private def hParamVals (env : IEnv) : List (String × PExpr) :=
  env.vals.map (fun (n, v) => (n, .int v)) ++ env.nvals.map fun (n, (v, w, signed)) =>
    let value : PExpr :=
      if env.stale.contains n then .unsupported "ParamRef:override-type" (staleMsg2 n)
      else if signed && w != 32 then
        .unsupported "ParamRef:signed-width"
          s!"signed parameter '{n}' has width {w}, which the hierarchy substitution cannot preserve in a wider context"
      else if signed && w == 32 then .int v
      else
        let bits := PExpr.lit (LVec.ofInt w v)
        if signed then .cast true bits else bits
    (n, value)

theorem hParamVals_int_binding (n : String) (v : Int) :
    (hParamVals { vals := [(n, v)] }).lookup n = some (.int v) := by
  simp [hParamVals]

theorem hParamVals_signed_narrow_refusal :
    (hParamVals { nvals := [("P", (-8, 4, true))] }).lookup "P" =
      some (.unsupported "ParamRef:signed-width"
        "signed parameter 'P' has width 4, which the hierarchy substitution cannot preserve in a wider context") := by
  rfl

mutual
private def hLhs (pfx : String) : PLhs → PLhs
  | .ident n => .ident (pfx ++ n)
  | .bitSel n i => .bitSel (pfx ++ n) (hExpr pfx i)
  | .partSel n a b => .partSel (pfx ++ n) (hExpr pfx a) (hExpr pfx b)
  | .arrayElem n is => .arrayElem (pfx ++ n) (is.map (hExpr pfx))
  | .arrayBitSel n is bit =>
      .arrayBitSel (pfx ++ n) (is.map (hExpr pfx)) (hExpr pfx bit)
  | .arrayPart n is m a b => .arrayPart (pfx ++ n) (is.map (hExpr pfx)) m (hExpr pfx a) (hExpr pfx b)
  | .aggregateMember n path =>
      .aggregateMember (pfx ++ n) (path.map fun (field, ix) => (field, ix.map (hExpr pfx)))
  | .concat xs => .concat (hLhsList pfx xs)
termination_by structural lhs => lhs

private def hLhsList (pfx : String) : List PLhs → List PLhs
  | [] => []
  | x :: xs => hLhs pfx x :: hLhsList pfx xs
termination_by structural xs => xs
end

mutual
private def hStmt (pfx : String) : PStmt → PStmt
  | .localDecl n w init => .localDecl (pfx ++ n) w (init.map (hExpr pfx))
  | .automaticDecl n w init => .automaticDecl (pfx ++ n) w (init.map (hExpr pfx))
  | .blockingAssign n e => .blockingAssign (pfx ++ n) (hExpr pfx e)
  | .nbaAssign n e => .nbaAssign (pfx ++ n) (hExpr pfx e)
  | .blockingAssignL l e => .blockingAssignL (hLhs pfx l) (hExpr pfx e)
  | .nbaAssignL l e => .nbaAssignL (hLhs pfx l) (hExpr pfx e)
  | .ifStmt c a b => .ifStmt (hExpr pfx c) (hStmt pfx a) (hOptStmt pfx b)
  | .block xs => .block (hStmtList pfx xs)
  | .forLoop i a c s b => .forLoop i (hExpr pfx a) (hExpr pfx c) (hExpr pfx s) (hStmt pfx b)
  | .caseStmt e xs d m c => .caseStmt (hExpr pfx e)
      (hCaseList pfx xs) (hOptStmt pfx d) m c
  | e@(.unsupported ..) => e

private def hOptStmt (pfx : String) : Option PStmt → Option PStmt
  | none => none
  | some s => some (hStmt pfx s)

private def hStmtList (pfx : String) : List PStmt → List PStmt
  | [] => []
  | s :: rest => hStmt pfx s :: hStmtList pfx rest

private def hCaseList (pfx : String) : List (List PExpr × PStmt) → List (List PExpr × PStmt)
  | [] => []
  | (ps, b) :: rest =>
      (ps.map (hExpr pfx), hStmt pfx b) :: hCaseList pfx rest
end


private def hProcess (pfx : String) (clockMap : List (String × String)) : PProcess → PProcess
  | .alwaysFF c b => .alwaysFF (clockMap.lookup c |>.getD (pfx ++ c)) (hStmt pfx b)
  | .alwaysFFNegedge c b => .alwaysFFNegedge (clockMap.lookup c |>.getD (pfx ++ c)) (hStmt pfx b)
  | .alwaysPlain c b => .alwaysPlain (clockMap.lookup c |>.getD (pfx ++ c)) (hStmt pfx b)
  | .alwaysComb b => .alwaysComb (hStmt pfx b)
  | .alwaysLatch b => .alwaysLatch (hStmt pfx b)
  | .alwaysImplicit b => .alwaysImplicit (hStmt pfx b)
  | .alwaysEvent events b => .alwaysEvent (events.map fun e => { e with signal := pfx ++ e.signal }) (hStmt pfx b)
  | .alwaysFFR c r b hi => .alwaysFFR (clockMap.lookup c |>.getD (pfx ++ c))
      (clockMap.lookup r |>.getD (pfx ++ r)) (hStmt pfx b) hi
  | .assign n e => .assign (pfx ++ n) (hExpr pfx e)
  | .assignL l e => .assignL (hLhs pfx l) (hExpr pfx e)
  | .initial b => .initial (hStmt pfx b)
  | e@(.unsupported ..) => e

private def hItems : List GenItem → Option PInst
  | [] => none
  | .inst i :: _ => some i
  | .process _ :: rest | .decl _ :: rest | .localParam _ :: rest
  | .unsupported .. :: rest => hItems rest
  | _ :: rest => hItems rest
termination_by structural xs => xs

private def childDesign (top : PDesign) (lib : List PDesign) (args : List Int) :
    Except String (PDesign × PInst × String) := do
  let env ← match top.paramEnvH { int32 := true } args with
    | .ok e => pure e
    | .timeout => throw "parameter elaboration timed out"
    | .unsupported e => throw e
  let some inst := hItems top.generates
    | throw "no child instance in source-shaped hierarchy"
  let some child := lib.find? (·.name == inst.module)
    | throw s!"module '{inst.module}' is not in the envelope library"
  let given ← inst.given env child
  let (child', _) ← child.atPoint given
  let pfx ← inst.prefix env
  pure (child', inst, pfx)

private def generatedInstances (env : IEnv) : Nat → List GenItem → Res (List (PInst × IEnv))
  | 0, _ => .timeout
  | fuel + 1, items => match items with
      | [] => .ok []
      | .inst i :: rest => do
          let tail ← generatedInstances env fuel rest
          .ok ((i, env) :: tail)
      | .process _ :: rest | .decl _ :: rest | .elabSystemTask .. :: rest =>
          generatedInstances env fuel rest
      | .localParam p :: rest => do
          let env' ← bindLocals env [p]
          generatedInstances env' fuel rest
      | .unsupported k t :: _ => .unsupported s!"{k}: {t}"
      | .genIf cond yes no :: rest => do
          let value ← match evalGenGuard env cond with
            | .ok v => pure v
            | .error e => .unsupported s!"generate if: {e}"
          let chosen := if value != 0 then yes else no
          let here ← generatedInstances env fuel chosen
          let tail ← generatedInstances env fuel rest
          .ok (here ++ tail)
      | .genFor _ g init bound step _ body :: rest => do
          let i ← match evalInt env init with | .ok x => .ok x | .error e => .unsupported e
          let values ← genvarSeqStep env g bound step fuel i
          let here ← values.foldlM (init := []) fun acc v => do
            let xs ← generatedInstances (env.bindVal g v) fuel body
            .ok (acc ++ xs)
          let tail ← generatedInstances env fuel rest
          .ok (here ++ tail)

/-! The hierarchy adapter has two source-shaped walks over the active generate
tree. `generatedInstances` above finds child module instances; this companion
walk retains the other active nodes for the parent design.  A generate-local
declaration is collected by `coreMemGeneratedDeclsList`, while this walk keeps
the source process nodes.  Instance nodes are consumed by the hierarchy merge
and therefore do not become a spurious `Instance` process in the merged E
design (IEEE 1800-2023 §§23.3.3, 27). -/
/-- The bodies of a generate loop in order, one for each value of the loop variable. -/
private def generatedParentIters (body : Int → Res (List PProcess)) : List Int → Res (List PProcess)
  | [] => .ok []
  | v :: vs => do
      let ps ← body v
      let qs ← generatedParentIters body vs
      .ok (ps ++ qs)

mutual
private def generatedParentItem (env : IEnv) (fuel : Nat) :
    GenItem → List (String × Int) → Res (List PProcess)
  | .process p, vals => .ok [coreMemSubstProcess { genvars := vals } p]
  | .elabSystemTask n path, vals => do
      elabSystemTask (coreMemBindVals env { genvars := vals }) n path
      .ok []
  | .decl _, _ | .localParam _, _ | .inst _, _ => .ok []
  | .unsupported k t, _ => .ok [.unsupported k t]
  | .genIf cond thenB elseB, vals =>
      match evalGenGuard (coreMemBindVals env { genvars := vals }) cond with
      | .error e => .unsupported s!"generate if: {e}"
      | .ok v => if v != 0 then generatedParentGo env fuel thenB vals
                 else generatedParentGo env fuel elseB vals
  | .genFor _label g initE bound step _rc body, vals =>
      let env' := coreMemBindVals env { genvars := vals }
      match evalInt env' initE with
      | .ok i0 => do
          let vs ← genvarSeqStep env' g bound step fuel i0
          generatedParentIters (fun v => generatedParentGo env fuel body ((g, v) :: vals)) vs
      | .error e => .unsupported s!"generate for: {e}"
termination_by structural it => it

private def generatedParentGo (env : IEnv) (fuel : Nat) :
    List GenItem → List (String × Int) → Res (List PProcess)
  | [], _ => .ok []
  | it :: rest, vals => do
      let ps ← generatedParentItem env fuel it vals
      let qs ← generatedParentGo env fuel rest vals
      .ok (ps ++ qs)
termination_by structural xs => xs
end

private def generatedParentList (env : IEnv) (fuel : Nat) (vals : List (String × Int)) (xs : List GenItem) :
    Res (List PProcess) := generatedParentGo env fuel xs vals

private structure HChild where
  child : PDesign
  decls : List Decl
  instances : List (PInst × IEnv)
  inst : PInst
  pfx : String
  parentPfx : String
  generated : List PProcess
  /-- Active declarations from the child's generate tree.  They are
      elaborated in the child's scope before hierarchy prefixing, then kept
      as declarations in the merged canonical memory design (§27.4). -/
  generatedDecls : List PDecl

mutual
private def firstUnsupportedExprFuel : Nat → PExpr → Option (String × String)
  | 0, _ => none
  | fuel + 1, .unsupported kind text => some (kind, text)
  | fuel + 1, .unary _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .sysCall _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .reduce _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .cast _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .binary _ a b =>
      (firstUnsupportedExprFuel fuel a).orElse (fun _ => firstUnsupportedExprFuel fuel b)
  | fuel + 1, .ternary c a b =>
      (firstUnsupportedExprFuel fuel c).orElse (fun _ =>
        (firstUnsupportedExprFuel fuel a).orElse (fun _ => firstUnsupportedExprFuel fuel b))
  | fuel + 1, .concat xs => firstUnsupportedExprListFuel fuel xs
  | fuel + 1, .functionCall _ xs => firstUnsupportedExprListFuel fuel xs
  | fuel + 1, .resize _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .signedResize _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .squash2 _ a => firstUnsupportedExprFuel fuel a
  | fuel + 1, .bitSel a b =>
      (firstUnsupportedExprFuel fuel a).orElse (fun _ => firstUnsupportedExprFuel fuel b)
  | fuel + 1, .repl a b =>
      (firstUnsupportedExprFuel fuel a).orElse (fun _ => firstUnsupportedExprFuel fuel b)
  | fuel + 1, .partSel a b c =>
      (firstUnsupportedExprFuel fuel a).orElse (fun _ =>
        (firstUnsupportedExprFuel fuel b).orElse (fun _ => firstUnsupportedExprFuel fuel c))
  | fuel + 1, .arrayElem _ xs => firstUnsupportedExprListFuel fuel xs
  | fuel + 1, .arrayPart _ xs _ a b =>
      (firstUnsupportedExprListFuel fuel xs).orElse (fun _ =>
        (firstUnsupportedExprFuel fuel a).orElse (fun _ => firstUnsupportedExprFuel fuel b))
  | fuel + 1, .aggregateMember _ path => firstUnsupportedPathFuel fuel path
  | fuel + 1, .packageAggElem _ _ index => firstUnsupportedExprFuel fuel index
  | fuel + 1, _ => none

private def firstUnsupportedExprListFuel : Nat → List PExpr → Option (String × String)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, e :: rest =>
      (firstUnsupportedExprFuel fuel e).orElse (fun _ => firstUnsupportedExprListFuel fuel rest)

private def firstUnsupportedPathFuel : Nat → List (Option String × Option PExpr) → Option (String × String)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, (_, expr?) :: rest =>
      (expr?.bind (firstUnsupportedExprFuel fuel)).orElse (fun _ => firstUnsupportedPathFuel fuel rest)

private def firstUnsupportedStmtExprFuel : Nat → PStmt → Option (String × String)
  | 0, _ => none
  | fuel + 1, .blockingAssign _ e => firstUnsupportedExprFuel fuel e
  | fuel + 1, .nbaAssign _ e => firstUnsupportedExprFuel fuel e
  | fuel + 1, .blockingAssignL _ e => firstUnsupportedExprFuel fuel e
  | fuel + 1, .nbaAssignL _ e => firstUnsupportedExprFuel fuel e
  | fuel + 1, .localDecl _ _ init => init.bind (firstUnsupportedExprFuel fuel)
  | fuel + 1, .automaticDecl _ _ init => init.bind (firstUnsupportedExprFuel fuel)
  | fuel + 1, .ifStmt c yes no =>
      (firstUnsupportedExprFuel fuel c).orElse (fun _ =>
        (firstUnsupportedStmtExprFuel fuel yes).orElse (fun _ => no.bind (firstUnsupportedStmtExprFuel fuel)))
  | fuel + 1, .block body => firstUnsupportedStmtExprListFuel fuel body
  | fuel + 1, .forLoop _ init cond step body =>
      (firstUnsupportedExprFuel fuel init).orElse (fun _ =>
        (firstUnsupportedExprFuel fuel cond).orElse (fun _ =>
          (firstUnsupportedExprFuel fuel step).orElse (fun _ => firstUnsupportedStmtExprFuel fuel body)))
  | fuel + 1, .caseStmt subject items default? _ _ =>
      (firstUnsupportedExprFuel fuel subject).orElse (fun _ =>
        firstUnsupportedCaseExprFuel fuel items |>.orElse (fun _ => default?.bind (firstUnsupportedStmtExprFuel fuel)))
  | fuel + 1, .unsupported kind text => some (kind, text)

private def firstUnsupportedStmtExprListFuel : Nat → List PStmt → Option (String × String)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, stmt :: rest =>
      (firstUnsupportedStmtExprFuel fuel stmt).orElse (fun _ => firstUnsupportedStmtExprListFuel fuel rest)

private def firstUnsupportedCaseExprFuel : Nat → List (List PExpr × PStmt) → Option (String × String)
  | 0, _ => none
  | fuel + 1, [] => none
  | fuel + 1, (patterns, body) :: rest =>
      (firstUnsupportedExprListFuel fuel patterns).orElse (fun _ =>
        (firstUnsupportedStmtExprFuel fuel body).orElse (fun _ => firstUnsupportedCaseExprFuel fuel rest))

private def firstUnsupportedExpr (e : PExpr) := firstUnsupportedExprFuel 4096 e
private def firstUnsupportedStmtExpr (stmt : PStmt) := firstUnsupportedStmtExprFuel 4096 stmt

private def childInputPort (child : PDesign) (name : String) : Bool :=
  child.decls.any (fun d => d.isInput && d.name == name)

private def childProcessViolation (child : PDesign) : PProcess → Option (String × String)
  | .alwaysFFR _ reset body _ =>
      if !childInputPort child reset then
        some ("Clock:reset", s!"asynchronous reset '{reset}' in generated child is not an input port")
      else
        firstUnsupportedStmtExpr body
  | .alwaysFF _ body | .alwaysFFNegedge _ body | .alwaysPlain _ body
  | .alwaysComb body | .alwaysLatch body | .alwaysImplicit body
  | .initial body => firstUnsupportedStmtExpr body
  | .alwaysEvent _ body => firstUnsupportedStmtExpr body
  | .assign _ value | .assignL _ value => firstUnsupportedExpr value
  | .unsupported kind text => some (kind, text)

private def childShapeViolation (child : PDesign) : Option (String × String) :=
  -- A one-rank unpacked declaration is part of the same source-shaped
  -- hierarchy memory route as a top-level declaration.  Keep it in the
  -- merged `CoreMemDesign.memories` array instead of rejecting every child
  -- memory here.  Unsupported ranks or shapes are checked by the existing
  -- `memShapeWithId?` admission when the merged design is instantiated.
  child.processes.findSome? (childProcessViolation child)
end

private def childFor (env : IEnv) (lib : List PDesign) (i : PInst) (parentPfx : String := "") :
    Res HChild :=
  match lib.find? (·.name == i.module) with
  | none => .unsupported s!"module '{i.module}' is not in the envelope library"
  | some child =>
      -- Resolve the instance path in the active parent environment for every
      -- child.  Flattened memory metadata is restored after the child point is
      -- selected, so it must not force a separate generated-path refusal.
      match i.given env child, i.prefix env with
      | .error e, _ => .unsupported e
      | _, .error e => .unsupported e
      | .ok given, .ok pfx =>
          match child.atPoint given with
          | .ok (child', cargs) => do
              -- A child generate is source-shaped until its own parameter
              -- point is known.  Expand that retained node at the child's
              -- point before hoisting the process into the parent; dropping
              -- it here turns a driven output into an initial x (IEEE
              -- 1800-2023 §§27.4, 23.3.3).
              let cenv ← match child'.paramEnvH { int32 := true, functions := child'.functions } cargs with
                | .ok e => .ok e
                | .timeout => .timeout
                | .unsupported e => .unsupported s!"child paramEnvH: {e}"
              let child' := hParamDesign (hParamVals cenv) child'
              let child'' := { child' with decls := restoreFlatMemDecls child'.decls }
              match childShapeViolation child'' with
              | some (kind, text) =>
                  .unsupported s!"{kind}: {text}"
              | none =>
                  -- A module declaration with ports but no executable body is a
                  -- cell/interface boundary, not a source module whose output can
                  -- be flattened as a port-connection driver.  Keep the macro
                  -- loud and name it before constructing assignments that would
                  -- read undeclared child signals.
                  if child''.processes.isEmpty && child''.generates.isEmpty &&
                      child''.primitives.isEmpty then
                    .unsupported s!"module '{child''.name}' has no body"
                  else
                    -- Port-width checks need scalar declarations only.  Retain
                    -- source-shaped unpacked declarations for the canonical memory
                    -- merge instead of sending them through the scalar `instDecl`
                    -- boundary, which intentionally refuses `UnpackedDecl:memory`.
                    let childPortDecls := child''.decls.filter (fun pd => pd.unpackedDims.isEmpty)
                    let childDecls ← buildDeclsCalls cenv childPortDecls
                    let generated ← generatedParentList cenv
                      (PDesign.surfaceFuel cargs) [] child''.generates
                    let (generatedDecls, _) ← coreMemGeneratedDeclsList cenv
                      (PDesign.surfaceFuel cargs) {} child''.generates
                    let signedConnViolation : Option String := i.conns.findSome? (fun conn =>
                      match conn with
                      | .input port (some actual) _ =>
                          match childDecls.find? (·.name == port), selfWidth2 env [] actual with
                          | some dc, some aw =>
                              if dc.isSigned && aw != dc.width then
                                some (signedPortWidthMsg port dc.width aw)
                              else none
                          | _, _ => none
                      | .output port (some target) =>
                          match childDecls.find? (·.name == port), instLhs2 env [] target with
                          | some dc, .ok (_, tw) =>
                              if dc.isSigned && tw != dc.width then
                                some (signedPortWidthMsg port dc.width tw)
                              else none
                          | _, _ => none
                      | _ => none)
                    match coreMemFirstUnsupportedOther child'' generated child''.others with
                    | some (kind, text) =>
                        .unsupported s!"E memory route does not yet admit module member '{kind}' ({text})"
                    | none =>
                        match signedConnViolation with
                        | some msg => .unsupported s!"PortConn:signed-width: {msg}"
                        | none =>
                            -- Bind nested actuals in the original child scope. Hoisted
                            -- literals no longer carry their declaration or range.
                            let instances ← generatedInstances cenv
                              (PDesign.surfaceFuel cargs) child'.generates
                            -- Port actuals live in the enclosing generate scope.  Close
                            -- both parameter and active-genvar references before the
                            -- connection is hoisted.  This keeps indexed `+:`, `-:` and
                            -- constant-range targets on the ordinary assignment-left
                            -- geometry path (IEEE 1800-2023 §§7.4.6, 11.5.1).
                            let inst := { i with conns := i.conns.map (hParamConn (hParamVals env)) }
                            .ok { child := child'', decls := childDecls, instances, inst,
                                  pfx := parentPfx ++ pfx, parentPfx, generated, generatedDecls }
          | .error e => .unsupported e

/-! Whole aggregate output ports are continuous drivers of the parent
aggregate. The canonical aggregate store copies the source-shaped root cell,
retaining all member and index paths without flattening the declaration. -/
/-- Build a one-child source-shaped memory design. The child may contain the
parameter-sized unpacked storage; parent and child parameter names remain
source-shaped, so `PDesign.instantiateCoreMem` binds dimensions at the top point. -/
def CoreMemDesign.ofHierarchy (top : PDesign) (lib : List PDesign) (args : List Int) :
    Res CoreMemDesign :=
  do
  let env ← match top.paramEnvH { int32 := true, functions := top.functions } args with
    | .ok e => .ok e
    | .timeout => .timeout
    | .unsupported e => .unsupported e
  -- The parent expressions are now at this concrete parameter point.  Keep
  -- that source-shaped width information when merging child ports, so a
  -- parameter-narrowed parent signal is not mistaken for its default-width
  -- expression by the hierarchy width guard.
  let top := hParamDesign (hParamVals env) top
  let (generatedDecls, _) ← coreMemGeneratedDeclsList env
    (PDesign.surfaceFuel args) {} top.generates
  -- The scalar width table is only for packed declarations used by hierarchy
  -- port checks.  Source-shaped unpacked declarations belong to the native
  -- memory table built later by `instantiateCoreMem`, and sending them through
  -- `buildDeclsCalls` would trigger the scalar `instDecl` refusal
  -- `UnpackedDecl:memory` before canonical E can admit the memory.
  let topDecls ← buildDeclsCalls env (top.decls.filter (fun pd => pd.unpackedDims.isEmpty))
  let topEnv := { env with widths := topDecls.map fun dc => (dc.name, dc.width) }
  let generatedPs ← generatedParentList env
    (PDesign.surfaceFuel args) [] top.generates
  let insts ← generatedInstances env (PDesign.surfaceFuel args) top.generates
  -- Keep the environment produced while expanding the parent's generate tree.
  -- It carries the active genvar binding needed by a generated instance's
  -- port expressions and hierarchy prefix (§27.4).  Nested instances already
  -- use their returned environment below; the top-level walk must do the
  -- same so a generated child is handled by the ordinary hierarchy route.
  let direct ← insts.mapM fun (i, ie) => childFor ie lib i
  let rec nested (fuel : Nat) (parent : HChild) : Res (List HChild) := do
    match fuel with
    | 0 => .unsupported "23.3: hierarchy expansion fuel exhausted"
    | fuel + 1 =>
    let here ← parent.instances.mapM fun (i, ie) => childFor ie lib i parent.pfx
    let tails ← here.mapM (nested fuel)
    .ok (here ++ tails.flatten)
  let tails ← direct.mapM (nested (PDesign.surfaceFuel args))
  let children := direct ++ tails.flatten
  let connectionViolation : Option String := children.findSome? (fun c =>
    c.inst.conns.findSome? (fun conn =>
      match conn with
      | .inout port _ =>
          some s!"PortConn:InOut: instance '{c.inst.name}' port '{port}' is bidirectional and requires IEEE 1800-2023 §6.6 net-driver resolution"
      | .unsupported port kind text =>
          some s!"{kind}: instance '{c.inst.name}' port '{port}': {text}"
      | _ => none))
  let _ ← match connectionViolation with
    | some msg => .unsupported msg
    | none => .ok ()
  let signedPortViolation : Option String := children.findSome? (fun c =>
    c.inst.conns.findSome? (fun conn =>
      match conn with
      | .input port (some actual) _ =>
          match c.decls.find? (·.name == port), selfWidth2 topEnv [] actual with
          | some dc, some aw =>
              if dc.isSigned && aw != dc.width then
                some (signedPortWidthMsg port dc.width aw)
              else none
          | _, _ => none
      | .output port (some target) =>
          match c.decls.find? (·.name == port), instLhs2 topEnv [] target with
          | some dc, .ok (_, tw) =>
              if dc.isSigned && tw != dc.width then
                some (signedPortWidthMsg port dc.width tw)
              else none
          | _, _ => none
      | _ => none))
  let signedPortGuard : Res Unit := match signedPortViolation with
    | some msg => .unsupported s!"PortConn:signed-width: {msg}"
    | none => .ok ()
  let _ ← signedPortGuard
  let childDecls := children.flatMap fun c => (c.child.decls ++ c.generatedDecls).map fun pd => { pd with
      name := c.pfx ++ pd.name
      -- Declaration initializers do not pass through hProcess.
      init := pd.init.map fun e =>
        match (coreMemCallsOf e.constDeps).find? (· != sizeCastName) with
        | some name => childCallRefusal name
        | none => e
      isInput := false
      isOutput := false }
  let childCellRefs := children.flatMap fun c => c.child.cellRefs.map fun r =>
    { r with name := c.pfx ++ r.name, base := c.pfx ++ r.base }
  let childPs := children.flatMap fun c =>
    let clockMap := c.inst.conns.filterMap fun conn =>
      match conn with
      | .input port (some (.ident actual)) _ => some (port, c.parentPfx ++ actual)
      | _ => none
    (c.child.processes ++ c.generated).map (hProcess c.pfx clockMap)
  let inputPs := children.flatMap fun c => c.inst.conns.filterMap fun conn =>
      match conn with
      | .input port (some actual) _ =>
          match actual with
          | .arrayElem _ [] => some (.assignL (.arrayElem (c.pfx ++ port) []) (hExpr c.parentPfx actual))
          | _ => some (.assign (c.pfx ++ port) (hExpr c.parentPfx actual))
      | _ => none
  let outputPs := children.flatMap fun c => c.inst.conns.filterMap fun conn =>
      match conn with
      | .output port (some (.aggregateMember parent path)) =>
          some (.assignL (hLhs c.parentPfx (.aggregateMember parent path))
            (.aggregateMember (c.pfx ++ port) []))
      | .output port (some target) => some (.assignL (hLhs c.parentPfx target) (.ident (c.pfx ++ port)))
      | _ => none
  let merged := { top with
      decls := top.decls ++ generatedDecls ++ childDecls
      -- Port connections are continuous drivers.  Place child processes
      -- before generated output drivers, and parent processes after those
      -- drivers, so the canonical one-pass settle sees both combinational
      -- child outputs and edge-child updates before parent assignments
      -- (IEEE 1800-2023 §§4.5, 23.2.2).  This is an elaboration-order
      -- choice, not a source rewrite.
      processes := inputPs ++ childPs ++ outputPs ++ top.processes ++ generatedPs
      generates := []
      others := top.others ++ children.flatMap fun c => c.child.others
      -- Child localparams and widths were closed at the child's concrete
      -- point above.  Do not reintroduce the child's function declarations
      -- into the merged parent scope.  The parent table is sufficient for
      -- any remaining source-shaped parent expressions.
      functions := top.functions,
      cellRefs := top.cellRefs ++ childCellRefs }
  match PDesign.instantiateCoreMem merged [] with
  | .ok d => .ok d
  | .timeout => .timeout
  | .unsupported e => .unsupported e

/-! Ordinary hierarchy entry: the same canonical memory representation is
used after parser-native child elaboration and port connection merging. -/
def PDesign.instantiateE2H (d : PDesign) (lib : List PDesign) (args : List Int) :
    Res CoreMemDesign := do
  -- Containment (as `PDesign.instantiateCoreMem`): edge-process loops run the unbounded
  -- `forValues2` and must carry the loop range certificate.
  -- Keep the historical declaration-level refusal when a hierarchical memory
  -- route reaches the scalar parameter-width boundary before it can build the
  -- native memory table. The loaded design remains inspectable and reports the
  -- same named declaration refusal that the pre-canonical route exposed.
  match CoreMemDesign.ofHierarchy d lib args with
  | .ok E => if E.loopsCert then .ok E else .unsupported coreMemLoopRefusal
  | .timeout => .timeout
  | .unsupported msg =>
      match d.decls.find? (fun pd => !pd.unpackedDims.isEmpty) with
      | some pd =>
          if msg.startsWith "ConversionExpression:parameter-dependent-width" then
            .unsupported s!"decl '{pd.name}': unpacked array storage outside E (UnpackedDecl:memory)"
          else .unsupported msg
      | none => .unsupported msg
  /- The old one-child path is retained in the source below as a reference for
     the port-connection shape; generated instances use the same hProcess rule. -/
  /-
  match childDesign top lib args with
  | .error e => .unsupported s!"Instance:memory: {e}"
  | .ok (child, inst, pfx) =>
    let childDecls := child.decls.map fun pd => { pd with
      name := pfx ++ pd.name
      isInput := false
      isOutput := false }
    let clockMap := inst.conns.filterMap fun c =>
      match c with | .input port (some (.ident actual)) _ => some (port, actual) | _ => none
    let childPs := child.processes.map (hProcess pfx clockMap)
    let inputPs := inst.conns.filterMap fun c =>
      match c with
      | .input port (some actual) _ => some (.assign (pfx ++ port) actual)
      | _ => none
    let outputPs := inst.conns.filterMap fun c =>
      match c with
      | .output port (some (.ident target)) => some (.assign target (.ident (pfx ++ port)))
      | _ => none
    let merged := { top with
      decls := top.decls ++ childDecls
      processes := top.processes ++ inputPs ++ childPs ++ outputPs
      generates := []
      others := top.others ++ child.others }
    match PDesign.instantiateCoreMem merged args with
    | .ok d => .ok d
    | .timeout => .timeout
    | .unsupported e => .unsupported e -/


end LeanModels.Sv.Kernel
