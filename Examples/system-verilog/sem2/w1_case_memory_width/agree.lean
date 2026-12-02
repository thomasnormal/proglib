import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

/-!
# W1 containment receipt

IEEE 1800-2023 §12.5 compares a case subject and its items at the widest
operand width.  The current canonical-E case executor has no context width for
a memory read, so this exact shape is a named refusal until the width-aware
case bridge is landed.  The source is intentionally unchanged from the
clean-room differential fixture.
-/

namespace Examples.«system-verilog».sem2.w1_case_memory_width

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 d22 from
  "Examples/system-verilog/sem2/w1_case_memory_width/d22_memff_nocast.sv.json"
load_design_sv2 d23 from
  "Examples/system-verilog/sem2/w1_case_memory_width/d23_memff_nocast_p.sv.json"

def refusal : String :=
  "CaseStatement:memory-width"

#guard match PDesign.instantiateCoreMem d22.pdesign [] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false

#guard match PDesign.instantiateCoreMem d23.pdesign [4] with
  | .unsupported message => message == refusal
  | .ok _ | .timeout => false

#guard match PDesign.instantiateCoreMem d23.pdesign [8] with
  | .ok _ => true
  | .unsupported _ | .timeout => false

#guard match PDesign.instantiateCoreMem d23.pdesign [40] with
  | .ok _ => true
  | .unsupported _ | .timeout => false

end Examples.«system-verilog».sem2.w1_case_memory_width
