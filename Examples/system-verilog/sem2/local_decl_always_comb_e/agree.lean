import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.local_decl_always_comb_e
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 localDeclAlwaysComb from
  "Examples/system-verilog/sem2/local_decl_always_comb_e/local_decl_always_comb_e.sv.json"

#guard match localDeclAlwaysComb.sem.processes.toList with
  | [.alwaysComb body] => body.symExec localDeclAlwaysComb.sem [] |>.isSome
  | _ => false

end Examples.«system-verilog».sem2.local_decl_always_comb_e
