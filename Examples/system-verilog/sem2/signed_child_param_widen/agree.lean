/-
Signed narrow-to-wide child-parameter forwarding receipt for IEEE 1800-2023
§§6.20.2, 11.6, and 11.8.  The parent parameter's signed 16-bit source
width is preserved while forwarding to the signed 32-bit child parameter;
the child's assignment to the 64-bit output then sign-extends the converted
value.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace Examples.«system-verilog».sem2.signed_child_param_widen.agree

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 signedParentWiden from
  "Examples/system-verilog/sem2/signed_child_param_widen/signed_child_param_widen.sv.json"

#guard match signedParentWiden.e 65535 with
  | .ok d => d.processes.size == 2
  | _ => false

#guard match run2 (signedParentWiden.sem 65535) σ_src 1000 [[]] with
  | .ok [st] => (SvState.lookup st "value").map LVec.toBinString ==
      some "1111111111111111111111111111111111111111111111111111111111111111"
  | _ => false

#guard match run2 (signedParentWiden.sem 32767) σ_src 1000 [[]] with
  | .ok [st] => (SvState.lookup st "value").map LVec.toBinString ==
      some "0000000000000000000000000000000000000000000000000111111111111111"
  | _ => false


end Examples.«system-verilog».sem2.signed_child_param_widen.agree
