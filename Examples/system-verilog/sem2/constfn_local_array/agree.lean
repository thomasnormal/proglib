import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.constfn_local_array
open LeanModels.Sv LeanModels.Sv.Kernel
#guard_msgs (drop error) in
load_design_sv2 constfnLocalArray
  from "Examples/system-verilog/sem2/constfn_local_array/constfn_local_array.sv.json"
#guard constfnLocalArray.pdesign.packageParams.length > 0
private def retainedLocalArray : Bool :=
  constfnLocalArray.pdesign.functions.any fun f =>
    f.name.endsWith "first_nonzero" &&
      match f.stmts with
      | some (.decl _ _ _ _ _ dims :: _) => !dims.isEmpty
      | _ => false
#guard retainedLocalArray
private def pkgEnv : IEnv :=
  match bindPackageEnums { int32 := true, functions := constfnLocalArray.pdesign.functions } constfnLocalArray.pdesign.enums with
  | .ok e => (bindPackageParams e constfnLocalArray.pdesign.packageParams).toOption.getD {}
  | _ => {}
#guard (pkgEnv.packageFVal "constfn_local_array_pkg" "P_OK").map (fun (v, _, _) => v.toBinString) == some "1"
end Examples.«system-verilog».sem2.constfn_local_array
