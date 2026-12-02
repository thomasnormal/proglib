/-
The source-shaped pair is retained as two parser-native processes.  The
ordinary scalar-cycle route refuses the level-sensitive latch process, so this
receipt claims no canonical value for the scheduler race.  The differential
receipt records the pinned simulator traces separately.
-/
import LeanModels.Sv.Ingest2
namespace Examples.«system-verilog».sem2.two_latch_race_e.agree
open LeanModels.Sv
load_design_sv2 race from
  "Examples/system-verilog/sem2/two_latch_race_e/two_latch_race_e.sv.json"

#guard match race.sem.processes.toList with
  | [.alwaysComb _, .unsupported "AlwaysLatch"
      "level-sensitive latch process is outside the scalar cycle tier"] => true
  | _ => false
#guard match race.pdesign.processes with
  | [.alwaysComb _, .alwaysLatch _] => true
  | _ => false
end Examples.«system-verilog».sem2.two_latch_race_e.agree
