import LeanModels.C.C23.Stmt

/-!
# PNVI-ae stage (a): explicit state and changed-syntax boundary

This stage records the state that later pointer/integer stages will thread.
It does not alter the evaluator. `pnviChangedExpr` is a parser-AST predicate,
so the old evaluator remains the definition for every expression outside the
predicate's syntax set.
-/

namespace LeanModels.C.C23

open LeanModels.C

/-- Syntax whose meaning changes when the PNVI-ae state is available. The
predicate consumes clang's ingested AST nodes through `Expr.subexprs` and does
not inspect or reparse source text. -/
def pnviChangedExpr (e : LeanModels.C.Expr) : Bool :=
  LeanModels.C.Expr.subexprs e |>.any fun node =>
    match node with
    | .implicitCast castKind .. | .cast castKind .. =>
        castKind == "PointerToIntegral" || castKind == "IntegralToPointer"
    | .binop op .. => op == "==" || op == "!="
    | _ => false

def pnviChangedStmt (s : LeanModels.C.Stmt) : Bool :=
  LeanModels.C.Stmt.ownExprs s |>.any pnviChangedExpr

def pnviChangedExpr_decidable (e : LeanModels.C.Expr) : Decidable (pnviChangedExpr e = true) :=
  inferInstance

def pnviChangedStmt_decidable (s : LeanModels.C.Stmt) : Decidable (pnviChangedStmt s = true) :=
  inferInstance

end LeanModels.C.C23
