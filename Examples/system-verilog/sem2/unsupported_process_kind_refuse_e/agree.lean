/- The canonical E admission guard refuses every unsupported statement in a
   combinational, implicit-event, or latch process.  The parser kind remains
   diagnostic text and must not select a permissive route. -/
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.unsupported_process_kind_refuse_e

open LeanModels.Sv
open LeanModels.Sv.Kernel

def kinds : List String :=
  ["AssignmentExpression:target",
   "AssignmentExpression:packed-vector-part-select",
   "AssignmentExpression:unpacked-array-element"]

def refusedIn (make : PStmt → PProcess) (kind : String) : Bool :=
  match coreMemUnsupportedProcViol [make (.unsupported kind "target")] with
  | some got => got == kind
  | none => false

#guard kinds.all (refusedIn .alwaysComb)
#guard kinds.all (refusedIn .alwaysImplicit)
#guard kinds.all (refusedIn .alwaysLatch)

end Examples.«system-verilog».sem2.unsupported_process_kind_refuse_e
