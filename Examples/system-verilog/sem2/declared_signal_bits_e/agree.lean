import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.declared_signal_bits_e

open LeanModels.Sv LeanModels.Sv.Kernel

load_design_sv2 declaredSignalBitsE
  from "Examples/system-verilog/sem2/declared_signal_bits_e/declared_signal_bits_e.sv.json"

#guard declaredSignalBitsE.pdesign.others == []
#guard declaredSignalBitsE.pdesign.decls.any (fun d => d.name == "signal_value")
#guard declaredSignalBitsE.pdesign.decls.any (fun d => d.name == "result")

end Examples.«system-verilog».sem2.declared_signal_bits_e
