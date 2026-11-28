/- Canonical memory-route receipt for negative-edge process loudness.
   IEEE 1800-2023 §9.4.2 retains the source edge.  This provisional memory
   route refuses it explicitly instead of silently skipping the process. -/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.MemCycle

namespace Examples.«system-verilog».sem2.n1m_neg.agree

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 n1m_neg from "Examples/system-verilog/sem2/n1m_neg/n1m_neg.sv.json"
load_design_sv2 n1m_negonly from "Examples/system-verilog/sem2/n1m_negonly/n1m_negonly.sv.json"

def negStim : List SvState := [
  [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 8 1)],
  [("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 8 2)],
  [("clk", LVec.ofNat 1 1), ("d", LVec.ofNat 8 255)],
  [("clk", LVec.ofNat 1 0), ("d", LVec.ofNat 8 3)]]

def memoryRefusal (p : PDesign) : Bool :=
  match instantiateMem2 p [] 2000 with
  | .ok d => match runMem2 d 2000 negStim with
    | .unsupported msg => msg == "AlwaysPosedge:edge: negative-edge clock is outside the provisional memory cycle route"
    | _ => false
  | _ => false

#guard memoryRefusal n1m_neg.pdesign
#guard memoryRefusal n1m_negonly.pdesign

end Examples.«system-verilog».sem2.n1m_neg.agree
