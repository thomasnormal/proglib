import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
namespace Examples.«system-verilog».sem2.unsigned_bound_e
open LeanModels.Sv LeanModels.Sv.Kernel
load_design_sv2 unsignedBound from
  "Examples/system-verilog/sem2/unsigned_bound_e/unsigned_bound_e.sv.json"
load_design_sv2 unsignedBoundTypes from
  "Examples/system-verilog/sem2/unsigned_bound_e/unsigned_bound_types.sv.json"
#guard unsignedBound.pdesign.others == []
#guard match PDesign.instantiateCoreMem unsignedBound.pdesign [3] with
  | .ok d => d.scalar.decls.any (fun x => x.name == "y" && x.width == 4) &&
      d.scalar.decls.any (fun x => x.name == "z" && x.width == 4)
  | _ => false
#guard unsignedBoundTypes.pdesign.others == []
#guard match PDesign.instantiateCoreMem unsignedBoundTypes.pdesign [3, 3, 3, 3, 3] with
  | .ok d =>
      d.scalar.decls.any (fun x => x.name == "y_iu" && x.width == 4) &&
      d.scalar.decls.any (fun x => x.name == "y_bp" && x.width == 4) &&
      d.scalar.decls.any (fun x => x.name == "y_lp" && x.width == 4) &&
      d.scalar.decls.any (fun x => x.name == "y_lu" && x.width == 4) &&
      d.scalar.decls.any (fun x => x.name == "y_bu" && x.width == 4)
  | _ => false
#guard (evalIntExact ({ nvals := [("P", (0, 32, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 0
#guard (evalIntExact ({ nvals := [("P", (1, 32, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 1
#guard (evalIntExact ({ nvals := [("P", (2147483647, 32, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 2147483647
#guard (evalIntExact ({ nvals := [("P", (2147483648, 32, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 2147483648
#guard (evalIntExact ({ nvals := [("P", (4294967295, 32, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 4294967295
#guard (evalIntExact ({ nvals := [("P", (4294967296, 64, false))], int32 := true } : IEnv)
    (.paramRef "P" none)).toOption == some 4294967296
end Examples.«system-verilog».sem2.unsigned_bound_e
