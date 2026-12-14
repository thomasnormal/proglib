import LeanModels.Sv.Ingest2
import LeanModels.Sv.SvaContract
namespace Examples.«system-verilog».sem2.sva_property_ast_default_clock_e

open LeanModels.Sv

load_design_sv2 svaPropertyAstDefaultClock from
  "Examples/system-verilog/sem2/sva_property_ast_default_clock_e/sva_property_ast_default_clock_e.sv.json"

#guard match svaPropertyAstDefaultClock.pdesign.properties with
  | [{ name := "p_default", kind := "assert", clock := some "clk", ast := some _, .. }] => true
  | _ => false

#guard match svaPropertyAstDefaultClock.pdesign.properties[0]? with
  | some p => match SvaContract.ofProperty ({} : IEnv) [] p with
    | .ok c => c.source.clock == some "clk"
    | .error _ => false
  | none => false

end Examples.«system-verilog».sem2.sva_property_ast_default_clock_e
