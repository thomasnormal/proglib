import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.generate_bound_parameter_e

open LeanModels.Sv

load_design_sv2 generatedBoundParameter from
  "Examples/system-verilog/sem2/generate_bound_parameter_e/generate_bound_parameter_e.sv.json"

#guard generatedBoundParameter.pdesign.name == "generate_bound_parameter_source"
#guard generatedBoundParameter.pdesign.generates.length == 1
#guard generatedBoundParameter.plib.length == 1
#guard match generatedBoundParameter.plib[0]? with
  | some checker => checker.name == "generate_bound_parameter_checker" &&
      checker.generates.length == 1 && checker.properties.length == 1
  | none => false
#guard match generatedBoundParameter.plib[0]? with
  | some checker => match checker.properties[0]? with
    | some property => property.name == "a" && property.clock == some "clk" &&
        property.ast.isSome
    | none => false
  | none => false

end Examples.«system-verilog».sem2.generate_bound_parameter_e
