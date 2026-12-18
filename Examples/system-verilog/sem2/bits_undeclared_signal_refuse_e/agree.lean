import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.bits_undeclared_signal_refuse_e

/-! Canonical E keeps the `$bits` expression on its Slang node and refuses
    the ordinary route because this tier has no declared-signal metadata. -/
#guard_msgs (drop error) in
load_design_sv2 bitsUndeclaredSignalRefuseE from
  "Examples/system-verilog/sem2/bits_undeclared_signal_refuse_e/bits_undeclared_signal_refuse_e.sv.json"

end Examples.«system-verilog».sem2.bits_undeclared_signal_refuse_e
