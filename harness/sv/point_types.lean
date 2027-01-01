/- Read-only observation of the same canonical E point as runner_ecanon.
   One JSON request per line. No simulator or independent SV evaluator here. -/
import Lean
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

open Lean (Json toJson)
open LeanModels.Sv LeanModels.Sv.Kernel

namespace PointTypes

private def requireResult {α : Type} : Res α → Except String α
  | .ok x => .ok x
  | .timeout => .error "timeout"
  | .unsupported e => .error e

private def scalar (width : Nat) (signed two : Bool) (dims : Option (List (Int × Int))) :=
  Json.mkObj [("width", toJson width), ("signed", toJson signed),
    ("two", toJson two), ("dims", toJson dims)]

mutual
private def aggregate : AggType → Json
  | .scalar t => scalar t.width t.signed (!t.fourState) none
  | .array l r t => Json.mkObj [("range", toJson (l,r)), ("elem", aggregate t)]
  | .struct fs => Json.mkObj [("fields", toJson (fields fs))]

private def fields : List (String × AggType) → List (String × Json)
  | [] => []
  | f :: rest => (f.1, aggregate f.2) :: fields rest
end

-- Preserve each conversion, including identity resizes. Probe2.norm would erase these.
private def expression : Expr2 → Json
  | .resize w a => toJson #[toJson "resize", toJson w, expression a]
  | .resizeSigned w a => toJson #[toJson "signed", toJson w, expression a]
  | .squash2 a => toJson #[toJson "squash", expression a]
  | .lit v => toJson ("lit", v.toBinString)
  | .ident n => toJson ("id", n)
  | .slice a lo w => toJson #[toJson "slice", toJson lo, toJson w, expression a]
  | .index a i w => toJson #[toJson "index", toJson w, expression a, expression i]
  | .reduce _ a | .unary _ a => toJson ("unary", expression a)
  | .binary _ a b | .scmp _ a b | .logical _ a b =>
      toJson #[toJson "binary", expression a, expression b]
  | .ternary a b c => toJson #[toJson "ternary", expression a, expression b, expression c]
  | .concat xs => toJson ("concat", xs.map (fun x => expression x))
  | .repl n a => toJson #[toJson "repl", toJson n, expression a]
  | .unsupported k _ => toJson ("hole", k)

-- Only whole-variable assignments have a unique destination key in this
-- slice. Keep duplicates for the join to reject. No value is executed here.
mutual
private def statements : PStmt → List PStmt
  | .block xs => statementList xs
  | .ifStmt _ a none => statements a
  | .ifStmt _ a (some b) => statements a ++ statements b
  | .caseStmt _ xs none _ _ => alternatives xs
  | .caseStmt _ xs (some d) _ _ => alternatives xs ++ statements d
  | .forLoop _ _ _ _ b => statements b
  | s => [s]

private def statementList : List PStmt → List PStmt
  | [] => []
  | x :: xs => statements x ++ statementList xs

private def alternatives : List (List PExpr × PStmt) → List PStmt
  | [] => []
  | x :: xs => statements x.2 ++ alternatives xs
end

private def body : CoreMemProc → List PStmt
  | .edge e => statements e.body
  | .comb b | .latch b | .initial b | .implicit b | .event _ b => statements b
  | _ => []

private def constantInfo (env : IEnv) (name : String) : Json :=
  let ref := PExpr.paramRef name none
  Json.mkObj [("value", toJson (evalIntExact env ref).toOption),
    ("type", toJson (ctype env ref).toOption)]

-- These internal operations establish the active children in ofHierarchy and
-- childFor. A fresh walk over d.generates would miss mistakes made by the
-- substitution *before* expansion. Resolve their actual names in this
-- harness only. A rename or signature change must fail elaboration.
private def hierarchyOp (op : Lean.Name) : Lean.Expr :=
  Lean.mkConst (Lean.mkPrivateNameCore `LeanModels.Sv.Kernel.HierarchyCoreMem
    (`LeanModels.Sv.Kernel ++ op))

elab "hierarchy_op%" op:ident : term => return hierarchyOp op.getId

private def substitutions : IEnv → List (String × PExpr) :=
  hierarchy_op% hParamVals
private def closeDesign : List (String × PExpr) → PDesign → PDesign :=
  hierarchy_op% hParamDesign
private def activeInstances : IEnv → Nat → List GenItem → Res (List (PInst × IEnv)) :=
  hierarchy_op% generatedInstances

private def bindings (lib : List PDesign) (depth : Nat) (path : String)
    (d : PDesign) (args : List Int) : Except String (List Json) := do
  let env ← requireResult (d.paramEnvH { int32 := true, functions := d.functions } args)
  let closed := closeDesign (substitutions env) d
  let items ← requireResult (activeInstances env (PDesign.surfaceFuel args) closed.generates)
  match depth with
  | 0 => if items.isEmpty then return [] else throw "instance depth exhausted"
  | n+1 =>
    let mut result := #[]
    for (i,scope) in items do
      let some child := lib.find? (·.name == i.module) | throw s!"missing {i.module}"
      let p := path ++ (← i.prefix scope)
      let (c,ca) ← child.atPoint (← i.given scope child)
      let ce ← requireResult (c.paramEnvH { int32 := true, functions := c.functions } ca)
      result := result.push (Json.mkObj [("path", toJson p), ("module", toJson c.name),
        ("values", toJson (c.params.map fun q => (q.name, constantInfo ce q.name)))])
      result := result ++ (← bindings lib n p c ca).toArray
    return result.toList

-- writeMemoryAssign selects a cell by label, not a scalar instLhs2 bit
-- offset. Only use the constant branch of evalIndexLocals. No run-time
-- index is inferred from the design's initial state.
private def cellLabel (E : CoreMemDesign) (md : CoreMemDecl) (ix : PExpr) : Option Int := do
  guard md.shape.dims.isEmpty
  let _ ← (evalInt E.env ix).toOption
  let .ok idx := E.evalIndex E.env E.elems E.initial ix | none
  md.shape.pathIndex? [PExpr.indexSigned E.env ix] [idx]

private def observe (input : String) (params : Json) : Except String Json := do
  let (pd,lib) ← loadHierString input
  for (n,_) in (← params.getObj?).toList do
    unless pd.params.any (·.name == n) do throw s!"unknown parameter {n}"
  let given ← pd.params.mapM fun p => do
    match params.getObjVal? p.name with
    | .error _ => return none
    | .ok x => return some (← x.getInt?)
  let (d,args) ← pd.atPoint given
  let flat := lib.isEmpty || GenItem.listInstFree d.generates
  let E ← requireResult (if flat then PDesign.instantiateE2 d args
    else PDesign.instantiateE2H d lib args)
  let decls := E.scalar.decls.map fun dc =>
    (dc.name, scalar dc.width dc.isSigned dc.twoState (E.env.dims.lookup dc.name),
     dc.init.map (·.toBinString))
  let mems ← E.memories.mapM fun m => do
    let dims ← evalDims E.env m.source.unpackedDims
    return (m.source.name, scalar m.shape.elemWidth m.shape.signed m.source.twoState
      (E.env.dims.lookup m.source.name), dims)
  let aggs := E.aggregates.map fun a => (a.source.name, aggregate a.ty)
  let mut assigns := #[]
  let mut windows := #[]
  let mut cells := #[]
  for proc in E.processes, j in [:E.processes.size] do
    if let .assign (.ident n) v := proc then
      let x := (E.compiledAssigns[j]?.join).map expression
      assigns := assigns.push (n, x, v.hasSizeCast)
    else if let .assign lhs v := proc then
      -- HierarchyCoreMem connects an unpacked input by a whole-memory
      -- copy. It has no packed window. Keep a distinct endpoint kind.
      if let .arrayElem dst [] := lhs then
        let endpoint : Option Json := do
          let .arrayElem src [] := v | none
          let d ← E.memDecl? dst
          let s ← E.memDecl? src
          guard (d.shape.dims.isEmpty && s.shape.dims.isEmpty &&
            d.shape.msb == s.shape.msb && d.shape.lsb == s.shape.lsb)
          return toJson ("memory", src)
        assigns := assigns.push (dst, endpoint, false)
        continue
      if let .arrayElem n [ix] := lhs then
        if let some md := E.memDecl? n then
          let src := match v with | .ident s => some s | _ => none
          cells := cells.push (n, cellLabel E md ix, md.shape.elemWidth, src)
          continue
      if let .ok (.slice n lo w, _) := instLhs2 E.env E.elems lhs then
        windows := windows.push (n, lo, w)
  let mut widths := #[]
  for s in E.processes.toList.flatMap body do
    match s with
    | .localDecl n w _ | .automaticDecl n w _ => widths := widths.push (n,w)
    | .blockingAssign n v | .nbaAssign n v
    | .blockingAssignL (.ident n) v | .nbaAssignL (.ident n) v =>
      let rhs := (E.scalarWidth? n).map fun w => expression (fitAssignExpr2 E.env E.elems (some w) v)
      assigns := assigns.push (n, rhs, v.hasSizeCast)
    | _ => pure ()
  let children : Except String (List Json) := if flat then .ok [] else
    bindings lib (PDesign.surfaceFuel args) "" d args
  return Json.mkObj [("top", toJson d.name), ("decls", toJson decls),
    ("locals", toJson widths), ("windows", toJson windows), ("cells", toJson cells),
    ("constants", toJson (d.localParams.map fun q => (q.name, constantInfo E.env q.name))),
    ("assigns", toJson assigns), ("aggs", toJson aggs), ("mems", toJson mems),
    ("children", match children with | .ok x => toJson x | .error m => toJson m)]

end PointTypes

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    try
      let j ← IO.ofExcept (Json.parse line)
      let file ← IO.ofExcept ((j.getObjVal? "file").bind Json.getStr?)
      let params ← IO.ofExcept (j.getObjVal? "params")
      let data ← IO.FS.readFile file
      let request ← IO.ofExcept (j.getObjVal? "request")
      let output := match PointTypes.observe data params with
        | .ok result => result
        | .error msg => Json.mkObj [("error", toJson msg)]
      stdout.putStrLn (Json.mkObj [("request", request), ("observation", output)]).compress
    catch e => stdout.putStrLn (Json.mkObj [("error", toJson e.toString)]).compress
    stdout.flush
