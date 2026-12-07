/-
  Canonical-E receipts for procedural controls that are retained by Slang but
  outside the current time-zero executor.  The wait source reaches the normal
  CoreMem entry and refuses at initialState with its parser-native WaitStatement
  diagnostic.  No simulator value is claimed for this refusal-only row.
-/
import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.loader_procedural_family

open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 waitFixture
  from "Examples/system-verilog/sem2/loader_procedural_family/wait_fixture.sv.json"

#guard match waitFixture.e with
  | .ok d => match d.initialState with
      | .unsupported msg => msg.startsWith "WaitStatement: wait (a);"
      | _ => false
  | _ => false

end Examples.«system-verilog».sem2.loader_procedural_family
