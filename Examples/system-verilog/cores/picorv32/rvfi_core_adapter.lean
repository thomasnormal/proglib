import LeanModels.Refine.RvfiPorts
import LeanModels.Refine.RvfiAddi
import LeanModels.Sv.Kernel.CoreMemFast

/-!
# PicoRV32 canonical-E RVFI state adapter

This adapter restricts a canonical `CoreMemState` view to the declared RVFI
ports before applying the exact `RvfiPorts.decode` function.  It has no
defaults and does not reinterpret internal signals.  A future loaded-core
invariant can use this function at the post-edge cut point while retaining
the canonical fast-cycle refinement theorem.
-/

namespace Examples.«system-verilog».cores.picorv32.rvfi_core_adapter

open LeanModels.Sv
open LeanModels.Sv.Kernel
open LeanModels.Sv.Observe
open LeanModels.Refine
open LeanModels.Refine.RvfiPorts

def rvfiPortNames : List String :=
  ["rvfi_valid", "rvfi_order", "rvfi_insn", "rvfi_trap", "rvfi_halt",
   "rvfi_intr", "rvfi_mode", "rvfi_ixl", "rvfi_rs1_addr", "rvfi_rs2_addr",
   "rvfi_rs1_rdata", "rvfi_rs2_rdata", "rvfi_rd_addr", "rvfi_rd_wdata",
   "rvfi_pc_rdata", "rvfi_pc_wdata", "rvfi_mem_addr", "rvfi_mem_rmask",
   "rvfi_mem_wmask", "rvfi_mem_rdata", "rvfi_mem_wdata"]

def rvfiPortSample (d : CoreMemDesign) (st : CoreMemState) : PortSample :=
  ⟨rvfiPortNames.filterMap fun name =>
    (SvState.lookup (CoreMemState.view d st) name).map fun value => (name, value)⟩

theorem rvfiPortSample_read (d : CoreMemDesign) (st : CoreMemState)
    (name : String) :
    (rvfiPortSample d st).read name =
      if name ∈ rvfiPortNames then
        SvState.lookup (CoreMemState.view d st) name
      else none := by
  exact lookup_filterMap
    (fun n => SvState.lookup (CoreMemState.view d st) n) name rvfiPortNames

def rvfiObservation (d : CoreMemDesign) (st : CoreMemState) :
    Option RvfiObservation :=
  decode "rvfi_" (rvfiPortSample d st)

theorem rvfiObservation_memAddr_of_valid
    {d : CoreMemDesign} {st : CoreMemState} {row : RvfiObservation}
    {addr : Word}
    (hobs : rvfiObservation d st = some row)
    (hvalid : row.valid = true)
    (haddr : (rvfiPortSample d st).read "rvfi_mem_addr" = some (.ofBitVec addr)) :
    row.memAddr = addr := by
  have hv := decode_valid "rvfi_" (rvfiPortSample d st) row (by
    simpa [rvfiObservation] using hobs)
  have hv' : readBits 1 (rvfiPortSample d st) ("rvfi_" ++ "valid") = some 1 := by
    simpa [hvalid] using hv
  have hm : readBits 32 (rvfiPortSample d st) ("rvfi_" ++ "mem_addr") = some addr :=
    readBits_ofBitVec _ _ _ haddr
  change decode "rvfi_" (rvfiPortSample d st) = some row at hobs
  unfold decode at hobs
  rw [hv'] at hobs
  simp at hobs
  cases hp : readPayload "rvfi_" (rvfiPortSample d st) with
  | none => simp [hp] at hobs
  | some payload =>
      rw [hp] at hobs
      have hpayload := readPayload_memAddr_of_some hp hm
      simp at hobs
      exact (Payload.toObservation?_memAddr payload row hobs).trans hpayload

theorem rvfiObservation_memAddr_of_valid_view
    {d : CoreMemDesign} {st : CoreMemState} {row : RvfiObservation}
    {addr : Word}
    (hobs : rvfiObservation d st = some row)
    (hvalid : row.valid = true)
    (haddr : SvState.lookup (CoreMemState.view d st) "rvfi_mem_addr" =
      some (.ofBitVec addr)) :
    row.memAddr = addr := by
  apply rvfiObservation_memAddr_of_valid hobs hvalid
  rw [rvfiPortSample_read]
  simp only [show "rvfi_mem_addr" ∈ rvfiPortNames by decide, ite_true]
  exact haddr

theorem rvfiObservation_eq_decode (d : CoreMemDesign) (st : CoreMemState) :
    rvfiObservation d st = decode "rvfi_" (rvfiPortSample d st) := rfl

/-! A failed canonical cycle or a refused RVFI decode remains a `Res` failure.
    The wrapper is intentionally not a total `RvfiCycleMachine`: an invariant
    must first prove that both execution and observation decoding succeed. -/

def rvfiStep (d : CoreMemDesign) (st : CoreMemState) (entry : SvState) :
    Res (CoreMemState × RvfiObservation) := do
  let next ← d.fastStepCanonical st entry
  let row ← match rvfiObservation d next with
    | some row => .ok row
    | none => .unsupported "RVFI decode refused canonical post-state"
  pure (next, row)

theorem rvfiStep_ok_of_fast_and_decode
    {d : CoreMemDesign} {st next : CoreMemState} {entry : SvState}
    {row : RvfiObservation}
    (hstep : d.fastStepCanonical st entry = .ok next)
    (hdecode : rvfiObservation d next = some row) :
    rvfiStep d st entry = .ok (next, row) := by
  simp [rvfiStep, hstep, hdecode]

theorem rvfiStep_ok_iff_fast_and_decode
    {d : CoreMemDesign} {st next : CoreMemState} {entry : SvState}
    {row : RvfiObservation} :
    rvfiStep d st entry = .ok (next, row) ↔
      d.fastStepCanonical st entry = .ok next ∧
        rvfiObservation d next = some row := by
  constructor
  · intro h
    unfold rvfiStep at h
    cases hs : d.fastStepCanonical st entry with
    | timeout => simp [hs] at h
    | unsupported msg => simp [hs] at h
    | ok a =>
        simp only [hs, Res.ok_bind] at h
        cases hd : rvfiObservation d a with
        | none => simp [hd] at h
        | some b =>
            simp only [hd, pure] at h
            cases h
            exact ⟨rfl, hd⟩
  · rintro ⟨hstep, hdecode⟩
    exact rvfiStep_ok_of_fast_and_decode hstep hdecode

theorem rvfiStep_ok_iff_step_and_decode
    {d : CoreMemDesign} {st next : CoreMemState} {entry : SvState}
    {row : RvfiObservation} :
    rvfiStep d st entry = .ok (next, row) ↔
      d.step st entry = .ok next ∧
        rvfiObservation d next = some row := by
  rw [rvfiStep_ok_iff_fast_and_decode]
  rw [d.fastStepCanonical_eq_step]

/-! The adapter's partial executor is parameterized by the caller's mapping
from architectural inputs to the canonical SV entry.  Keeping that mapping
explicit prevents the port adapter from inventing a memory or reset model. -/
def rvfiExecutor (d : CoreMemDesign) (initial : CoreMemState)
    (entryOf : Input → SvState) : RvfiExecutor CoreMemState where
  init := initial
  run state input := rvfiStep d state (entryOf input)

theorem rvfiExecutor_run_ok_iff
    {d : CoreMemDesign} {initial : CoreMemState}
    {entryOf : Input → SvState} {st next : CoreMemState}
    {input : Input} {row : RvfiObservation} :
    (rvfiExecutor d initial entryOf).run st input = .ok (next, row) ↔
      d.step st (entryOf input) = .ok next ∧
        rvfiObservation d next = some row := by
  simpa [rvfiExecutor] using
    (rvfiStep_ok_iff_step_and_decode (d := d) (st := st)
      (next := next) (entry := entryOf input) (row := row))

theorem rvfiExecutor_refines_of_step
    {d : CoreMemDesign} {initial : CoreMemState}
    {entryOf : Input → SvState}
    {machine : RvfiCycleMachine CoreMemState}
    (hinit : initial = machine.init)
    (hstep : ∀ (state : CoreMemState) (input : Input),
      rvfiStep d state (entryOf input) = .ok (machine.step state input)) :
    (rvfiExecutor d initial entryOf).Refines machine := by
  constructor
  · exact hinit
  · intro state input
    exact hstep state input

theorem rvfiExecutor_addi_normalized
    (profile : LeanModels.Rv.PlatformProfile)
    (machine : RvfiCycleMachine CoreMemState)
    (rel : CoreMemState → RvMemoryState → Prop) (admit : Input → Prop)
    (d : CoreMemDesign)
    (initial : CoreMemState) (entryOf : Input → SvState)
    (hinit : rel machine.init (rvMemoryMachineWith profile).init)
    (haddi : ∀ (state : CoreMemState) (memoryState : RvMemoryState) (input : Input),
      rel state memoryState → admit input →
      let (state', observation) := machine.step state input
      if observation.valid then
        ∃ w rd rs1 imm,
          input.memory = memoryState.memory ∧
          observation.addiBoundary memoryState.arch input w rd rs1 imm ∧
          rel state'
            { arch := addiNext memoryState.arch rd rs1 imm,
              memory := memoryState.memory }
      else rel state' memoryState)
    (hinitial : initial = machine.init)
    (hstep : ∀ (state : CoreMemState) (input : Input),
      rvfiStep d state (entryOf input) =
        .ok (machine.step state input)) :
    ∀ (state : CoreMemState) (memoryState : RvMemoryState)
      (isaInputs : List Input),
      rel state memoryState →
      (∀ i ∈ isaInputs, admit i) →
      ∀ {start : Nat} {retirements : List Retirement},
        normalizeRvfiTrace? start
          (rvfiObservations machine state isaInputs) = some retirements →
        runRvfiExecutor (rvfiExecutor d initial entryOf)
            state isaInputs =
            .ok (rvfiStateAfter machine state isaInputs,
              rvfiObservations machine state isaInputs) ∧
          retirements = trace (rvMemoryMachineWith profile) memoryState
            (retireInputs machine.toCycleMachine state isaInputs) ∧
          rel (rvfiStateAfter machine state isaInputs)
            (machineStateAfter (rvMemoryMachineWith profile) memoryState
              (retireInputs machine.toCycleMachine state isaInputs)) := by
  intro state memoryState isaInputs hrel hall start retirements hnorm
  have hexec := rvfiExecutor_refines_of_step hinitial hstep
  have hcontract := rvfiCycleStepRefines_of_addi_memory profile machine rel admit
    hinit haddi
  exact runRvfiExecutor_normalized
    (rvfiExecutor d initial entryOf) machine
    (rvMemoryMachineWith profile) rel admit hexec hcontract
    state memoryState isaInputs hrel hall hnorm

end Examples.«system-verilog».cores.picorv32.rvfi_core_adapter

#print axioms Examples.«system-verilog».cores.picorv32.rvfi_core_adapter.rvfiExecutor_run_ok_iff
#print axioms Examples.«system-verilog».cores.picorv32.rvfi_core_adapter.rvfiExecutor_refines_of_step
#print axioms Examples.«system-verilog».cores.picorv32.rvfi_core_adapter.rvfiExecutor_addi_normalized
