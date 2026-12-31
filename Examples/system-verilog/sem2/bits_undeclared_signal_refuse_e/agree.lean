import LeanModels.Sv.Ingest2

namespace Examples.«system-verilog».sem2.bits_undeclared_signal_refuse_e

/-! Canonical E keeps the `$bits` expression on its Slang node and resolves it
    from the declared packed signal type. -/
load_design_sv2 bitsDeclaredSignal from
  "Examples/system-verilog/sem2/bits_undeclared_signal_refuse_e/bits_undeclared_signal_refuse_e.sv.json"

end Examples.«system-verilog».sem2.bits_undeclared_signal_refuse_e
