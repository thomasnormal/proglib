/-
Signed narrow child-parameter substitution receipt for IEEE 1800-2023
§§6.20.2, 11.6, and 11.8.  The parent and child both declare `P` as a
signed four-bit parameter.  The hierarchy route preserves that source width
and signedness, then the 64-bit output assignment sign-extends `4'b1000`.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

namespace Examples.«system-verilog».sem2.signed_child_param.agree

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 signedParent from
  "Examples/system-verilog/sem2/signed_child_param/signed_child_param.sv.json"

#guard match signedParent.e 8 with
  | .ok d => d.processes.size == 2
  | _ => false

#guard match PDesign.instantiateE2H signedParent.pdesign signedParent.plib [8] with
  | .ok d => d.processes.size == 2
  | _ => false

#guard match run2 (signedParent.sem 8) σ_src 1000 [[]] with
  | .ok [st] => (SvState.lookup st "value").map LVec.toBinString ==
      some "1111111111111111111111111111111111111111111111111111111111111000"
  | _ => false

#guard match run2 (signedParent.sem 7) σ_src 1000 [[]] with
  | .ok [st] => (SvState.lookup st "value").map LVec.toBinString ==
      some "0000000000000000000000000000000000000000000000000000000000000111"
  | _ => false

end Examples.«system-verilog».sem2.signed_child_param.agree
