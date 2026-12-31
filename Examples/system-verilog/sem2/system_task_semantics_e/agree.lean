import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec

namespace Examples.«system-verilog».sem2.system_task_semantics_e
open LeanModels.Sv
open LeanModels.Sv.Kernel

load_design_sv2 displayCond from "Examples/system-verilog/sem2/system_task_semantics_e/display_cond.sv.json"
load_design_sv2 displayEvent from "Examples/system-verilog/sem2/system_task_semantics_e/display_event.sv.json"
load_design_sv2 fatalNotReached from "Examples/system-verilog/sem2/system_task_semantics_e/fatal_not_reached.sv.json"
load_design_sv2 fatalReached from "Examples/system-verilog/sem2/system_task_semantics_e/fatal_reached.sv.json"
load_design_sv2 fatalAfter from "Examples/system-verilog/sem2/system_task_semantics_e/fatal_after.sv.json"
load_design_sv2 fatalArgumentSideeffect from "Examples/system-verilog/sem2/system_task_semantics_e/fatal_argument_sideeffect_refuse.sv.json"

#guard match displayCond.pdesign.processes with
  | [.alwaysFF _ _] => true
  | _ => false
#guard match displayEvent.pdesign.processes with
  | [.alwaysEvent _ _] => true
  | _ => false
#guard match fatalNotReached.pdesign.processes with
  | [.alwaysFF _ _] => true
  | _ => false
#guard match fatalReached.pdesign.processes with
  | [.alwaysFF _ _] => true
  | _ => false
#guard match fatalAfter.pdesign.processes with
  | [.alwaysFF _ _] => true
  | _ => false
#guard match fatalArgumentSideeffect.pdesign.processes with
  | [.alwaysFF _ (.block [_, .ifStmt _ (.unsupported "SysCall:$fatal:side-effect" _) _])] => true
  | _ => false

#guard match displayCond.e with
  | .ok d => coreMemSupportedB d.processes.toList = true
  | _ => false
#guard match displayEvent.e with
  | .ok d => coreMemSupportedB d.processes.toList = true
  | _ => false
#guard match fatalNotReached.e with
  | .ok d => coreMemSupportedB d.processes.toList = true
  | _ => false
#guard match fatalReached.e with
  | .ok d => coreMemSupportedB d.processes.toList = true
  | _ => false
#guard match fatalAfter.e with
  | .ok d => coreMemSupportedB d.processes.toList = true
  | _ => false

private def displayStimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 0)]]

private def fatalNotReachedStimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 1)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 1)]]

private def fatalReachedStimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 1)]]

def displayRows : Res (List CoreMemState) := do
  let d ← displayCond.e
  runCoreMemRows d d.initial displayStimulus

def displayEventRows : Res (List CoreMemState) := do
  let d ← displayEvent.e
  runCoreMemRows d d.initial displayStimulus

def fatalNotReachedRows : Res (List CoreMemState) := do
  let d ← fatalNotReached.e
  runCoreMemRows d d.initial fatalNotReachedStimulus

def fatalReachedRows : Res (List CoreMemState) := do
  let d ← fatalReached.e
  runCoreMemRows d d.initial fatalReachedStimulus

private def fatalAfterStimulus : List SvState :=
  [[("clk", LVec.ofNat 1 0), ("fire", LVec.ofNat 1 0)],
   [("clk", LVec.ofNat 1 1), ("fire", LVec.ofNat 1 1)]]

def fatalAfterRows : Res (List CoreMemState) := do
  let d ← fatalAfter.e
  runCoreMemRows d d.initial fatalAfterStimulus

def fatalArgumentSideeffectRows : Res (List CoreMemState) := do
  let d ← fatalArgumentSideeffect.e
  runCoreMemRows d d.initial fatalAfterStimulus

#guard match displayRows with | .ok rows => rows.length == 4 | _ => false
#guard match displayEventRows with | .ok rows => rows.length == 4 | _ => false
#guard match fatalNotReachedRows with | .ok rows => rows.length == 2 | _ => false
#guard match fatalReachedRows with
  | .unsupported msg => msg.contains "SimulationTerminated:SysCall:$fatal:arguments"
  | _ => false
#guard match fatalAfterRows with
  | .unsupported msg => msg.contains "SimulationTerminated:SysCall:$fatal:arguments"
  | _ => false
#guard match fatalArgumentSideeffectRows with
  | .unsupported msg => msg.contains "SysCall:$fatal:side-effect"
  | _ => false

end Examples.«system-verilog».sem2.system_task_semantics_e
