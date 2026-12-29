import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.signed_function_memory_index
open LeanModels.Sv
open LeanModels.Sv.Kernel

def memoryDecl : PDecl :=
  { name := "memory", type := .packed [⟨.int 3, .int 0⟩] (some 4),
    unpackedDims := [{ msb := .int 0, lsb := .int 3 }] }
def memoryShape : MemShape := { name := "memory", elemWidth := 4, msb := 0, lsb := 3, id := {decl := 0} }
def indexFormal : PDecl :=
  { name := "idx", type := .packed [⟨.int 1, .int 0⟩] (some 2), isInput := true, isSigned := true }
def unsignedIndexFormal : PDecl :=
  { name := "idx", type := .packed [⟨.int 1, .int 0⟩] (some 2), isInput := true, isSigned := false }
def returnType : PType := .packed [⟨.int 3, .int 0⟩] (some 4)
def readFunction : PFunction :=
  { name := "read", formals := [indexFormal], returnType := returnType,
    body := .arrayElem "memory" [.ident "idx"] }
def readUnsignedFunction : PFunction :=
  { name := "read_unsigned", formals := [unsignedIndexFormal], returnType := returnType,
    body := .arrayElem "memory" [.ident "idx"] }
def readStatementFunction : PFunction :=
  { name := "read_stmt", formals := [indexFormal], returnType := returnType,
    body := .ident "read_stmt",
    stmts := some [.assign (.ident "read_stmt") (.arrayElem "memory" [.ident "idx"])] }
def readUnsignedStatementFunction : PFunction :=
  { name := "read_unsigned_stmt", formals := [unsignedIndexFormal], returnType := returnType,
    body := .ident "read_unsigned_stmt",
    stmts := some [.assign (.ident "read_unsigned_stmt") (.arrayElem "memory" [.ident "idx"])] }
def design : CoreMemDesign :=
  { name := "signed_function_memory_index", env :=
      { functions := [readFunction, readUnsignedFunction, readStatementFunction,
        readUnsignedStatementFunction], widths := [("idx", 2)] },
    elems := [("idx", 2)], scalar := { decls := #[], procs := #[] },
    scalarEdge := { decls := #[], procs := #[], name := "signed_function_memory_index" },
    memories := #[{ source := memoryDecl, shape := memoryShape }], processes := #[] }
def state : CoreMemState :=
  match design.initial.memory.writeId {decl := 0} 0 (LVec.ofNat 4 1) with
  | some m0 => match m0.writeId {decl := 0} 1 (LVec.ofNat 4 2) with
    | some m1 => match m1.writeId {decl := 0} 2 (LVec.ofNat 4 4) with
      | some m2 => match m2.writeId {decl := 0} 3 (LVec.ofNat 4 7) with
        | some m3 => { design.initial with memory := m3 }
        | none => design.initial
      | none => design.initial
    | none => design.initial
  | none => design.initial

/-- A direct memory-index row closes by kernel reduction.  It exercises the
mutual index/expression evaluator without changing the simulator fixture. -/
theorem evalIndex_kernel_row :
    design.evalIndex design.env design.elems state (.arrayElem "memory" [.int 1]) =
      .ok (LVec.ofNat 4 2) := by
  decide +kernel

/-- Fuel exhaustion is a named refusal, never a timeout or value. -/
theorem runtime_fuel_refusal_row :
    design.execRuntimeFnStmt design.env design.elems state 0 [] (.ret none) =
      .unsupported "SubroutineSymbol:function-body:fuel" := by
  simp [CoreMemDesign.execRuntimeFnStmt]

theorem runtime_fuel_refusal_stmts_row :
    design.execRuntimeFnStmts design.env design.elems state 0 [] [] =
      .unsupported "SubroutineSymbol:function-body:fuel" := by
  simp [CoreMemDesign.execRuntimeFnStmts]

#guard match design.evalFunction design.env design.elems state [] "read" [.lit (LVec.ofInt 2 (-2))] with
  | .ok value => value == LVec.xVec 4
  | _ => false
#guard match design.evalFunction design.env design.elems state [] "read" [.lit (LVec.ofInt 2 (-1))] with
  | .ok value => value == LVec.xVec 4
  | _ => false
#guard match design.evalFunction design.env design.elems state [] "read" [.lit (LVec.ofInt 2 1)] with
  | .ok value => value == LVec.ofNat 4 2
  | _ => false
#guard match design.evalFunction design.env design.elems state [] "read_unsigned" [.lit (LVec.ofInt 2 (-1))] with
  | .ok value => value == LVec.ofNat 4 7
  | _ => false
#guard match design.evalFunction design.env design.elems state [] "read_stmt" [.lit (LVec.ofInt 2 (-1))] with
  | .ok value => value == LVec.xVec 4
  | _ => false
#guard match design.evalFunction design.env design.elems state [] "read_unsigned_stmt" [.lit (LVec.ofInt 2 (-1))] with
  | .ok value => value == LVec.ofNat 4 7
  | _ => false
end Examples.«system-verilog».sem2.signed_function_memory_index
