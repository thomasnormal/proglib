import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.explicit_cast_enum_xz_e

/-! X and Z valued package enum members remain a named refusal at the
    explicit-cast arithmetic boundary.  The source-shaped arithmetic is
    recognized, then rejected because the enum value is not known. -/
#guard_msgs (drop error) in
load_design_sv2 explicitCastEnumXzE from
  "Examples/system-verilog/sem2/explicit_cast_enum_xz_e/explicit_cast_enum_xz_e.sv.json"

end Examples.«system-verilog».sem2.explicit_cast_enum_xz_e
