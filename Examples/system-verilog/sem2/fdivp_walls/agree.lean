import LeanModels.Sv.Ingest2
import LeanModels.Sv.Gen2
namespace Examples.«system-verilog».sem2.fdivp_walls
open LeanModels.Sv
set_option maxRecDepth 100000 in
load_design_sv2 fdivpGenerate from "Examples/system-verilog/sem2/fdivp_walls/fdivp_generate_localdecl.sv.json"
set_option maxRecDepth 100000 in
/-! The large exponent is a deliberate loader refusal. The envelope remains
parser-derived, while the bounded constant evaluator declines `2**8193` in a
constant context instead of wrapping it to a value. -/
 #guard_msgs (drop error) in
load_design_sv2 fdivpLargePow from "Examples/system-verilog/sem2/fdivp_walls/fdivp_large_pow.sv.json"

def unsupportedKinds (ps : Array Process2) : Array String :=
  ps.toList.filterMap (fun p => match p with | .unsupported k _ => some k | _ => none) |>.toArray

#guard match fdivpGenerate.pdesign.instantiate2 [8] 100 with
  | .ok d => unsupportedKinds d.processes ==
      #["GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign",
        "GenerateDecl:LocalParam", "GenerateDecl:UnpackedDecl", "GenerateDecl:UnpackedDecl", "Assign", "Assign"]
  | _ => false

end Examples.«system-verilog».sem2.fdivp_walls
