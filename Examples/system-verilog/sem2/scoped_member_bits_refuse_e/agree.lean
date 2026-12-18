import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.scoped_member_bits_refuse_e

/-! The package aggregate default is the first canonical-E wall. This keeps
    the source-shaped scoped-member `$bits` node in the envelope and refuses
    before an unsupported aggregate is silently evaluated. -/
#guard_msgs (drop error) in
load_design_sv2 scopedMemberBitsRefuseE from
  "Examples/system-verilog/sem2/scoped_member_bits_refuse_e/scoped_member_bits_refuse_e.sv.json"

end Examples.«system-verilog».sem2.scoped_member_bits_refuse_e
