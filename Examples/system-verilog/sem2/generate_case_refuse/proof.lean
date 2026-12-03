import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.generate_case_refuse
open LeanModels.Sv
set_option maxRecDepth 100000 in
load_design_sv2 generateCaseRefuse from
  "Examples/system-verilog/sem2/generate_case_refuse/generate_case_refuse.sv.json"
#guard generateCaseRefuse.pdesign.others.any fun (kind, _) =>
  kind == "CaseGenerate:unsupported"
end Examples.«system-verilog».sem2.generate_case_refuse
