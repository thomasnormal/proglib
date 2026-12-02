import LeanModels.Sv.Ingest2
import LeanModels.Sv.SeqProfile

namespace Examples.«system-verilog».seq_plain.proof

open LeanModels.Sv

load_design_sv2 plainAlways from "Examples/system-verilog/seq_plain/posedge_always_profile.sv.json"

#guard plainAlways.sem.ffOnlyProfileB == false
#guard match plainAlways.sem.processes.toList with
  | [.unsupported k t] => k == "ProceduralBlockSymbol:Always" && t ==
      "source-level event-controlled always is retained; the frozen process AST has no event-list constructor"
  | _ => false

end Examples.«system-verilog».seq_plain.proof
