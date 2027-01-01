import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.HierarchyCoreMem

/-! IEEE 1800-2023 §§23.9, 27.4 and 27.5. A selected generate block
introduces a separate scope. An explicit localparam and an implicit
loop localparam both hide a module declaration of the same name.
With LG=2 and d=0 the active outputs are 0110 and 1100, respectively.
The inactive arm of each design still copies d to all four bits. -/
namespace Examples.«system-verilog».sem2.generate_local_shadow_e.agree
open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 explicitLocal
  from "Examples/system-verilog/sem2/generate_local_shadow_e/shadow_local.sv.json"
load_design_sv2 loopLocal
  from "Examples/system-verilog/sem2/generate_local_shadow_e/genvar_end.sv.json"

private def checkScope (top : PDesign) (lib : List PDesign) (lg : Int) : Bool :=
  let checkOpen := match PDesign.instantiateE2H top lib [lg, 1] with
    | .unsupported msg => msg.startsWith "GenerateDecl:LocalParam"
    | _ => false
  let values := ["0", "1", "x", "z"]
  let checkClosed := match PDesign.instantiateE2H top lib [lg, 0] with
    | .ok design =>
        let rows := values.map fun bit => [("d", LVec.lit bit)]
        match runCoreMemRows design design.initial rows with
        | .ok states =>
            (states.map fun st => SvState.showSignal (CoreMemState.view design st) "q") ==
              ["0000", "1111", "xxxx", "zzzz"]
        | _ => false
    | _ => false
  checkOpen && checkClosed

#guard checkScope explicitLocal.pdesign explicitLocal.plib 2
#guard checkScope explicitLocal.pdesign explicitLocal.plib 3
#guard checkScope loopLocal.pdesign loopLocal.plib 2
#guard checkScope loopLocal.pdesign loopLocal.plib 3

end Examples.«system-verilog».sem2.generate_local_shadow_e.agree
