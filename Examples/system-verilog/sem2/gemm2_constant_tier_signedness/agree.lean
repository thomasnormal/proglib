import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.gemm2_constant_tier_signedness

load_design_sv2 gemm2ConstantTierSignedness
  from "Examples/system-verilog/sem2/gemm2_constant_tier_signedness/gemm2_constant_tier_signedness.sv.json"

#guard (gemm2ConstantTierSignedness.sem 2 1).decls.size > 0
#guard match gemm2ConstantTierSignedness.e 2 1 with | .ok _ => true | _ => false

end Examples.«system-verilog».sem2.gemm2_constant_tier_signedness
