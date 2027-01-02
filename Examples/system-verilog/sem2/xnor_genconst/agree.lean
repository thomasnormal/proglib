/-
The active generate condition uses bitwise XNOR (IEEE 1800-2023 §§11.4.8, 27.5).
Its integer expression is outside the generate evaluator. Pin both the scalar
geometry refusal and the underlying instantiation diagnostic. At N = 4,
Icarus 13.0 and Xcelium 26.09-s001 agree on y = a for all 256 four-state inputs.

  xnor_genconst.sv      — the SystemVerilog source
  xnor_genconst.sv.json — generated envelope (extractors/sv/extract.py --top xnor_genconst)
  agree.lean — THIS FILE
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.ClockGuard2

namespace Examples.«system-verilog».sem2.xnor_genconst.agree

open LeanModels.Sv

load_design_sv2 xnor_genconst from "Examples/system-verilog/sem2/xnor_genconst/xnor_genconst.sv.json"

#guard (xnor_genconst.sem 4).hasUnsupported
-- The geometry walk evaluates the active generate condition before
-- constructing the scalar design. Both routes must refuse this expression.
#guard match (xnor_genconst.sem 4).processes.toList with
  | [Process2.unsupported "Instantiate" msg] =>
      msg == "int32 range: expression outside generate integer guards"
  | _ => false
#guard match (xnor_genconst.pdesign.instantiateGDAlias2 [4]).processes.toList with
  | [Process2.unsupported "Instantiate" msg] =>
      msg == "generate if: expression outside generate integer guards"
  | _ => false

end Examples.«system-verilog».sem2.xnor_genconst.agree
