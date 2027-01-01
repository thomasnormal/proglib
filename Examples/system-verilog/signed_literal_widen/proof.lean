import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».signed_literal_widen

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 signedLiteralWiden
  from "Examples/system-verilog/signed_literal_widen/signed_literal_widen.sv.json"

#guard !(signedLiteralWiden.sem 4).hasUnsupported
#guard !(signedLiteralWiden.sem 8).hasUnsupported
#guard !(signedLiteralWiden.sem 16).hasUnsupported

/-- The admitted W=4 point agrees with both pinned simulators on the two
stimulus rows. -/
def rows4 : Res (List (String × String × String)) := do
  let e ← signedLiteralWiden.e 4
  let rs ← runCoreMemRows e e.initial
    [[("x", LVec.lit "1000"), ("u", LVec.lit "1000")],
     [("x", LVec.lit "0111"), ("u", LVec.lit "0111")]]
  .ok (rs.map fun s =>
    (SvState.showSignal (CoreMemState.view e s) "y",
      SvState.showSignal (CoreMemState.view e s) "mixed",
      SvState.showSignal (CoreMemState.view e s) "ge"))

#guard rows4 == .ok [("1000", "1000", "1"), ("0111", "0111", "1")]

/- The parser's signed literal marker is retained through instantiation.  A
   signed context receives `resizeSigned`, while the mixed unsigned context
   receives `resize` around the same signed literal.  These are source-shaped
   checks of the node mapping; the differential rows exercise their values. -/
def signedAdd : Expr2 → Bool
  | .binary .add (.ident _)
      (.resizeSigned _ (.resizeSigned 8 (.lit _))) => true
  | .resize _ e => signedAdd e
  | _ => false

def signedGe : Expr2 → Bool
  | .scmp .ge (.ident _)
      (.resizeSigned _ (.resizeSigned 8 (.lit _))) => true
  | .resize _ e => signedGe e
  | _ => false

def mixedZeroExtend : Expr2 → Bool
  | .binary .add _ (.resize _ (.resizeSigned 8 (.lit _))) => true
  | .resize _ e => mixedZeroExtend e
  | _ => false

def rhsExprs (N : Nat) : List Expr2 :=
  match (signedLiteralWiden.sem N).processes.toList with
  | [.assign _ y, .assign _ mixed, .assign _ ge] => [y, mixed, ge]
  | _ => []

-- At W=4 the sum is computed at eight bits before truncation. The
-- signed comparison also needs the missing operand extension, while the
-- unsigned common type of the mixed sum must not sign-extend u.
#guard match rhsExprs 4 with
  | [.resizeSigned 4 (.binary .add (.resizeSigned 8 (.ident "x")) _),
     .resize 4 (.binary .add (.resize 8 (.ident "u")) _),
     .scmp .ge (.resizeSigned 8 (.ident "x")) _] => true
  | _ => false

-- The operand alone cannot authorize a signed extension in a mixed
-- context. In particular 4'b1000 + 8'h10 must never compute 8'h08.
#guard match instExpr2 { widths := [("x", 4), ("u", 8)] } [] (some 8)
    (.binary (.m0 .add) (.cast true (.ident "x")) (.ident "u")) with
  | .binary .add (.unsupported "Resize:signed" _) _ => true
  | _ => false

#guard [8, 16].all fun N =>
  match rhsExprs N with
  | [y, mixed, ge] =>
      signedAdd y && signedGe ge && mixedZeroExtend mixed
  | _ => false

end Examples.«system-verilog».signed_literal_widen
