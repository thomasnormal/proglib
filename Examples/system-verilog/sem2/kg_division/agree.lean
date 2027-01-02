import LeanModels.Sv.Ingest2
import LeanModels.Sv.CombProcTactic
open LeanModels.Sv
open LeanModels.Sv.CombView
namespace Examples.«system-verilog».sem2.kg_division
load_design_sv2 kgDivision from "Examples/system-verilog/sem2/kg_division/kg_division.sv.json"
#check kgDivision.sem
#check kgDivision.e
#guard (kgDivision.sem 16 4).decls.size > 0
set_option maxHeartbeats 1000000 in
 theorem kg_structure (K G : Nat) (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hK32 : K < 2147483648) (hG32 : G < 2147483648) :
    CombDesign (kgDivision.sem K G) := by
  -- The signed quotient bounds both the geometry walk and the rank check.
  have hK0 : (0 : Int) ≤ K := by omega
  have hG0 : (0 : Int) ≤ G := by omega
  have hdiv0 : (0 : Int) ≤ (K : Int) / G := Int.ediv_nonneg hK0 hG0
  have hdivK : (K : Int) / G ≤ K := Int.ediv_le_self G hK0
  sv_structure
  all_goals omega
end Examples.«system-verilog».sem2.kg_division
