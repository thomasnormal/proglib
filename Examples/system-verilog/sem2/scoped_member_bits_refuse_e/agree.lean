import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.scoped_member_bits_refuse_e

/-! The packed package default is bound through the ordinary fixed-width
    constant route. The source-shaped scoped-member `$bits` node remains in
    the envelope and is evaluated at its retained member width. -/
#guard_msgs (drop error) in
load_design_sv2 scopedMemberBitsRefuseE from
  "Examples/system-verilog/sem2/scoped_member_bits_refuse_e/scoped_member_bits_refuse_e.sv.json"

end Examples.«system-verilog».sem2.scoped_member_bits_refuse_e
