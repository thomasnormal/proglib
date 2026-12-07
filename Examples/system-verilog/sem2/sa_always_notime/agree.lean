/-
  Canonical-E refusal receipt for an untimed `always` process.

  IEEE 1800-2023 §9.2.2.1 requires this process to advance simulation time.
  Slang reports the parser diagnostic `AlwaysWithoutTimingControl`, and the
  canonical E route preserves that diagnostic as a loud refusal rather than
  treating the process as a combinational shortcut.  No simulator value is
  claimed because the source has no terminating timed execution.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.sa_always_notime

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 saAlwaysNotime
  from "Examples/system-verilog/sem2/sa_always_notime/sa_always_notime.sv.json"

#guard match saAlwaysNotime.e with
  | .unsupported msg =>
      msg.startsWith "E memory route does not yet admit module member 'SlangAnalysis:AlwaysWithoutTimingControl'" &&
      msg.contains "always' procedure does not advance time"
  | _ => false

end Examples.«system-verilog».sem2.sa_always_notime
