import LeanModels.Sv.Ingest2
import LeanModels.Sv.Kernel.CoreMemExec
import LeanModels.Sv.Kernel.CoreMemResume
import LeanModels.Sv.Kernel.HierarchyCoreMem

/-!
Current ordinary-route probes for the PicoRV32 memory walls.  `load_design_sv2`
now exposes the canonical source-shaped memory family through `.sem` (and
`.e`); this file deliberately does not call the retired scalar or side-route
memory elaborators.  In particular, the hierarchy shape is checked through
the same user-facing family that the real-design loader uses, so a crash is
never mistaken for a refusal.
-/

open LeanModels.Sv
open LeanModels.Sv.Kernel

set_option maxRecDepth 100000 in
load_design_sv2 unpacked_cpuregs_wall
  from "Examples/system-verilog/cores/picorv32/walls/unpacked_cpuregs.sv.json"

/-! PicoRV32's one-rank `cpuregs` is admitted as one native memory. -/
#guard match unpacked_cpuregs_wall.sem 32 with
  | .ok d => d.memories.size == 1 && d.processes.size == 2
  | _ => false
#guard match unpacked_cpuregs_wall.e 32 with
  | .ok d => d.memories.size == 1 && d.processes.size == 2
  | _ => false

/-! The canonical time-zero settle now completes for the pinned parameter
point; the remaining performance wall is in later empty-input cycles. -/
#guard match unpacked_cpuregs_wall.e 32 with
  | .ok d => match d.initialState with | .ok _ => true | _ => false
  | _ => false

/-! Eight empty-input ordinary E cycles now complete at the pinned
RISCV_FORMAL point. -/
#guard match unpacked_cpuregs_wall.e 32 with
  | .ok d => match d.initialState with
    | .ok st => match runCoreMemRows d st [[], [], [], [], [], [], [], []] with
      | .ok rows => rows.length == 8
      | _ => false
    | _ => false
  | _ => false

/-! The loaded PicoRV32 canonical-E design reaches the source-shaped
same-event writer boundary before reset. The parser-native phase relation
keeps these choices explicit while the canonical executor remains refused. -/
set_option maxRecDepth 100000 in
load_design_sv2 picorv32_step_wall
  from "Examples/system-verilog/cores/picorv32/picorv32_r2.sv.json"
def resetHeldLowEntry (d : CoreMemDesign) : SvState :=
  d.scalar.decls.toList.filterMap fun dc =>
    if dc.isInput then some (dc.name, LVec.ofNat dc.width 0) else none
def pairCountAt (p : PProcess) : List PProcess → Nat
  | [] => 0
  | q :: rest => (if coreMemPreemptiveBlockingPair p q then 1 else 0) + pairCountAt p rest

def pairCount : List PProcess → Nat
  | [] => 0
  | p :: rest => pairCountAt p rest + pairCount rest

#guard picorv32_step_wall.pdesign.processes.length == 45
#guard pairCount picorv32_step_wall.pdesign.processes == 14
/-! Issue 13 (2026-11-30, 2026-12-02): the input-edge time-zero race and the §4.7
preemption condition are schedule detectors, no longer load-time refusals, so the
first refusal at this point is now the module member `SubroutineSymbol:kind`.
Restated pins: before the change it was `Event:time-zero`.  The retained
pre-change route now refuses one check later, at `Schedule:preemptive`: its
input-edge check is about an always_comb's time-zero activation, and the ten
`always @*` processes of this core are no longer ingested as always_comb
(audit finding 4: they keep their source kind, which has no time-zero run). -/
#guard (picorv32_step_wall.pdesign.processes.filter fun p =>
    match p with | .alwaysImplicit _ => true | _ => false).length == 10
#guard (picorv32_step_wall.pdesign.processes.filter fun p =>
    match p with | .alwaysComb _ => true | _ => false).length == 0
#guard match picorv32_step_wall.e 1 1 1 1 0 1 0 0 0 0 1 1 0 0 0 0 0 1 1 0 0 0 4294967295 0 16 4294967295 with
  | .unsupported msg =>
      msg.startsWith "E memory route does not yet admit module member 'SubroutineSymbol:kind'"
  | _ => false
#guard match PDesign.instantiateCoreMemFromRefusing { int32 := true, exactLoops := true }
    picorv32_step_wall.pdesign [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
      4294967295, 0, 16, 4294967295]
    (PDesign.surfaceFuel [1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
      4294967295, 0, 16, 4294967295]) with
  | .unsupported msg => msg.startsWith "Schedule:preemptive"
  | _ => false

set_option maxRecDepth 100000 in
load_design_sv2 net_z_memory_wall
  from "Examples/system-verilog/cores/picorv32/walls/net_z_memory.sv.json"

#guard match net_z_memory_wall.sem 4 with
  | .ok d => d.memories.size == 1 && d.processes.size == 1
  | _ => false
#guard net_z_memory_wall.pdesign.others ==
  [("NetSymbol:net-z", "pcpi_mul_wr")]
#guard net_z_memory_wall.pdesign.netMetadata ==
  [{ name := "pcpi_mul_wr", width := 1, netKind := "Wire", signed := false,
     fourState := true, isNet := true, driverReason := some "no driver: the net reads z" }]

set_option maxRecDepth 100000 in
load_design_sv2 task_memory_wall
  from "Examples/system-verilog/cores/picorv32/walls/task_memory.sv.json"

/-! An empty input-only task is an inert parser-shaped call.  Its declaration
is retained as the exact source-shaped admission marker. -/
#guard match task_memory_wall.sem 4 with
  | .ok d => d.memories.size == 1 && d.processes.size == 2
  | _ => false
#guard task_memory_wall.pdesign.others ==
  [("SubroutineSymbol:empty-task", "task empty_statement;\n    begin end\n  endtask")]

set_option maxRecDepth 100000 in
load_design_sv2 task_memory_comments_wall
  from "Examples/system-verilog/cores/picorv32/walls/task_memory_comments.sv.json"

/-! Comments inside the same empty task do not change its inert semantics. -/
#guard match task_memory_comments_wall.sem 4 with
  | .ok d => d.memories.size == 1 && d.processes.size == 2
  | _ => false
#guard task_memory_comments_wall.pdesign.others ==
  [("SubroutineSymbol:empty-task", "task empty_statement;\n    // This task is used by the `assert directive in non-formal mode to\n    // avoid empty statement (which are unsupported by plain Verilog syntax).\n    begin end\n  endtask")]

set_option maxRecDepth 100000 in
load_design_sv2 xz_memory_wall
  from "Examples/system-verilog/cores/picorv32/walls/xz_memory.sv.json"

#guard xz_memory_wall.pdesign.others == []
#guard match xz_memory_wall.sem 32 with
  | .ok d => d.memories.size == 1 && d.processes.size == 2
  | _ => false

set_option maxRecDepth 100000 in
load_design_sv2 memoryShapeB
  from "Examples/system-verilog/sem2/memory_shape_b_canonical_e/memory_shape_b_canonical_e.sv.json"

/-! Shape (b) retains a parameter-sized child memory.  The ordinary scalar
route refuses that declaration at the canonical E memory boundary until the
source-shaped child-memory path is admitted.  Keep the refusal explicit so a
hierarchy wall cannot be mistaken for an answered design. -/
#guard match memoryShapeB.sem 4 3 with
  | .unsupported msg => msg.contains "unpacked array storage outside E"
  | _ => false
