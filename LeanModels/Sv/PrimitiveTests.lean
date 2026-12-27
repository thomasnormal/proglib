import LeanModels.Sv.Kernel.CoreMemExec

open LeanModels.Sv
open LeanModels.Sv.Kernel

/-! Clause 28 primitive rows.  Each six n-input gate is exercised at arities
one through four, including the unary xnor complement and four-state rows.  The
conditional gate row checks that the closed admitted set stays a named
refusal. -/

#guard CoreMemPrimitive.evalOp "and" [.lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "and" [.lit "1", .lit "1", .lit "0"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "and" [.lit "1", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "or" [.lit "0"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "or" [.lit "0", .lit "0", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "or" [.lit "0", .lit "0"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xor" [.lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "xor" [.lit "1", .lit "1", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "xor" [.lit "1", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "1", .lit "1", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "1", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "nand" [.lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "nand" [.lit "1", .lit "1", .lit "0"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "nand" [.lit "1", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "nor" [.lit "0"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "nor" [.lit "0", .lit "0", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "nor" [.lit "0", .lit "0"] == .ok (.lit "1")
-- Four-input rows exercise the same clause-28 fold at the requested arity.
#guard CoreMemPrimitive.evalOp "and" [.lit "1", .lit "1", .lit "1", .lit "0"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "or" [.lit "0", .lit "0", .lit "0", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "xor" [.lit "1", .lit "1", .lit "1", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "1", .lit "1", .lit "1", .lit "1"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "nand" [.lit "1", .lit "1", .lit "1", .lit "0"] == .ok (.lit "1")
#guard CoreMemPrimitive.evalOp "nor" [.lit "0", .lit "0", .lit "0", .lit "1"] == .ok (.lit "0")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "x"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "xnor" [.lit "z", .lit "1", .lit "0"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "and" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "or" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "xor" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "nand" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "nor" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "buf" [.lit "z"] == .ok (.lit "x")
#guard CoreMemPrimitive.evalOp "not" [.lit "z"] == .ok (.lit "x")
#guard (match CoreMemPrimitive.checkOp "bufif1" with
  | .unsupported text => text.contains "bufif1"
  | _ => false)
#guard (match CoreMemPrimitive.evalOp "bufif1" [.lit "0", .lit "1"] with
  | .unsupported text => text.contains "bufif1"
  | _ => false)
