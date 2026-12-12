import LeanModels.Refine.Progress
import LeanModels.Refine.RvfiRv32iProgram

/-!
# All-prefix progress for mixed RVFI refinement

`Rv32iRvfiCycleTrace_of_step_refines` gives the end-to-end result for one
finite cycle window.  A real core runs on an unbounded cycle schedule, so its
refinement statement also needs an explicit progress witness: every finite
prefix of the target retirement-input stream is reached at some finite cycle
boundary.  This file states that witness for the packed RVFI boundary and
combines it with the mixed RV32I certificate.

The target is an input schedule rather than a guessed decoder stream.  The
per-cycle invariant remains responsible for identifying each valid row as an
admitted `Rv32iInstruction`; the progress witness only says where a target
prefix appears.  Thus no scheduler, retirement order, or instruction choice
is hidden in this layer.
-/

namespace LeanModels.Refine

open LeanModels.Rv

/-! ## Explicit progress at the RVFI cycle boundary -/

/-- Every finite target input prefix is retained by `retireInputs` at some
    finite boundary of the packed cycle schedule. -/
def Rv32iRetiresTarget {State : Type}
    (machine : RvfiCycleMachine State) (initial : State)
    (schedule target : Nat → Input) : Prop :=
  ∀ k : Nat, ∃ n : Nat,
    retireInputs machine.toCycleMachine initial (schedulePrefix schedule n) =
      schedulePrefix target k

theorem schedulePrefix_admit {α : Type} (schedule : Nat → α)
    (admit : α → Prop) (hschedule : ∀ n, admit (schedule n)) :
    ∀ n input, input ∈ schedulePrefix schedule n → admit input := by
  intro n
  induction n with
  | zero =>
      intro input hmem
      simp [schedulePrefix] at hmem
  | succ n ih =>
      intro input hmem
      simp only [schedulePrefix_succ, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact ih input hmem
      · exact hschedule n

/-! ## Mixed RV32I all-prefix theorem -/

/-! The result below is the public stream-level shape of the R2 claim.  A
loaded-core proof still supplies the indexed per-cycle invariant and the
progress witness; this structure keeps the resulting certificate, normalized
trace, and target-state relation together at each finite target prefix. -/

/-- A single target-prefix witness for an all-prefix RV32I refinement. -/
structure Rv32iPrefixRefinement {State : Type}
    (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop)
    (start : Nat) (coreState : State) (memoryState : RvMemoryState)
    (schedule target : Nat → Input) (k : Nat) where
  boundary : Nat
  program : List Rv32iInstruction
  certificate :
    Rv32iRvfiCycleTrace machine start coreState memoryState
      (schedulePrefix schedule boundary) program
  program_inputs_eq :
    rv32iProgramInputs memoryState program = schedulePrefix target k
  program_state_eq :
    rv32iProgramState memoryState program =
      rvMemoryStateAfter profile memoryState (schedulePrefix target k)
  trace_eq :
    normalizeRvfiTrace? start
        (rvfiObservations machine coreState (schedulePrefix schedule boundary)) =
      some (trace (rvMemoryMachineWith profile) memoryState
        (schedulePrefix target k))
  cycle_trace_eq :
    cycleTrace machine.toCycleMachine coreState
        (schedulePrefix schedule boundary) =
      trace (rvMemoryMachineWith profile) memoryState
        (schedulePrefix target k)
  state_rel :
    rel (rvfiStateAfter machine coreState (schedulePrefix schedule boundary))
      (rvMemoryStateAfter profile memoryState (schedulePrefix target k))

/-- The all-prefix stream refinement exposed to a loaded-core theorem. -/
def Rv32iAllPrefixRefinement {State : Type}
    (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop)
    (start : Nat) (coreState : State) (memoryState : RvMemoryState)
    (schedule target : Nat → Input) : Prop :=
  ∀ k : Nat,
    Nonempty (Rv32iPrefixRefinement profile machine rel start coreState
      memoryState schedule target k)

def Rv32iResetRefinement {State : Type}
    (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop)
    (schedule target : Nat → Input) : Prop :=
  Rv32iAllPrefixRefinement profile machine rel 0 machine.init
    (rvMemoryMachineWith profile).init schedule target

/-! ## Progress constructor for a loaded RVFI machine -/

/-- A finite certificate is required at every boundary of the supplied
    schedule.  The certificate retains the decoded mixed program, so the
    constructor below never infers a program from a captured retirement
    stream. -/
def Rv32iWindowCertificate {State : Type}
    (machine : RvfiCycleMachine State)
    (coreState : State) (memoryState : RvMemoryState)
    (schedule : Nat → Input) : Prop :=
  ∀ n, ∃ program,
    Rv32iRvfiCycleTrace machine 0 coreState memoryState
      (schedulePrefix schedule n) program

/-- Construct a typed finite RVFI trace directly from the strict per-cycle
    contract.  The returned relation carries the threaded architectural state,
    so a caller can reuse it at the next window boundary. -/
theorem rv32i_cycle_trace_of_step
    {State : Type} (machine : RvfiCycleMachine State)
    (rel : Nat → State → RvMemoryState → Prop) (admit : Input → Prop)
    (hstep : Rv32iCycleStepRefines machine rel admit)
    {start : Nat} {coreState : State} {memoryState : RvMemoryState}
    (cycles : List Input) (hrel : rel start coreState memoryState)
    (hall : ∀ input ∈ cycles, admit input) :
    ∃ program,
      Rv32iRvfiCycleTrace machine start coreState memoryState cycles program ∧
      rel (start + program.length)
        (rvfiStateAfter machine coreState cycles)
        (rv32iProgramState memoryState program) := by
  induction cycles generalizing start coreState memoryState with
  | nil =>
      refine ⟨[], .nil start coreState memoryState, ?_⟩
      simpa [rvfiStateAfter, rv32iProgramState] using hrel
  | cons input cycles ih =>
      have hadmit : admit input := hall input (by simp)
      have htail : ∀ input' ∈ cycles, admit input' := by
        intro input' hmem
        exact hall input' (by simp [hmem])
      have hcase := hstep start coreState memoryState input hrel hadmit
      cases hmachine : machine.step coreState input with
      | mk coreState' observation =>
          simp only [hmachine] at hcase
          by_cases hv : observation.valid = true
          · have hcase' := hcase
            simp only [hv] at hcase'
            rcases hcase' with
              ⟨instruction, hinput, horder, hboundary, hrel'⟩
            have hboundary' :
                Rv32iBoundary memoryState.arch
                  (rv32iProgramInput memoryState instruction) observation
                  (rv32iProgramStep memoryState instruction)
                  (rv32iProgramRetirement memoryState instruction) := by
              simpa [hinput] using hboundary
            obtain ⟨program, htrace, hfinal⟩ :=
              ih (start := start + 1) (coreState := coreState')
                (memoryState := rv32iProgramStep memoryState instruction)
                hrel' htail
            refine ⟨instruction :: program, ?_, ?_⟩
            · exact .retire hmachine hinput horder hboundary' htrace
            · simpa [rvfiStateAfter, rv32iProgramState, hmachine,
                List.length_cons, Nat.add_assoc, Nat.add_comm,
                Nat.add_left_comm] using hfinal
          · have hv' : observation.valid = false := by
              cases hvalue : observation.valid with
              | false => exact rfl
              | true => exact False.elim (hv hvalue)
            have hrel' : rel start coreState' memoryState := by
              simpa [hv, hv'] using hcase
            obtain ⟨program, htrace, hfinal⟩ :=
              ih (start := start) (coreState := coreState')
                (memoryState := memoryState) hrel' htail
            refine ⟨program, ?_, ?_⟩
            · exact .bubble hmachine hv' htrace
            · simpa [rvfiStateAfter, hmachine] using hfinal

/-- Every finite prefix of an admitted schedule has a typed window
    certificate when the indexed RV32I step invariant is available. -/
theorem rv32i_window_certificate_of_step
    {State : Type} (machine : RvfiCycleMachine State)
    (rel : Nat → State → RvMemoryState → Prop) (admit : Input → Prop)
    (hstep : Rv32iCycleStepRefines machine rel admit)
    (coreState : State) (memoryState : RvMemoryState)
    (schedule : Nat → Input) (hrel : rel 0 coreState memoryState)
    (hadmit : ∀ i, admit (schedule i)) :
    Rv32iWindowCertificate machine coreState memoryState schedule := by
  intro n
  obtain ⟨program, htrace, _⟩ :=
    rv32i_cycle_trace_of_step machine rel admit hstep
      (schedulePrefix schedule n) hrel (by
        intro input hinput
        have hinput' : input ∈ (List.range n).map schedule := by
          simpa [schedulePrefix_eq_map_range] using hinput
        rcases List.mem_map.1 hinput' with ⟨i, _, rfl⟩
        exact hadmit i)
  exact ⟨program, htrace⟩

/-- A strict RVFI step relation, an explicit finite certificate at every
    schedule boundary, and an explicit retirement-progress witness compose
    into the all-prefix R2 contract.  The theorem keeps the certificate and
    the progress witness separate.  In particular, it does not infer
    progress from safety or select a scheduler resolution. -/
theorem rv32i_progress_refinement
    {State : Type} (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop) (admit : Input → Prop)
    (hcontract : RvfiCycleStepRefines machine
      (rvMemoryMachineWith profile) rel admit)
    {coreState : State}
    (hrel : rel coreState (rvMemoryMachineWith profile).init)
    {schedule target : Nat → Input}
    (hadmit : ∀ i, admit (schedule i))
    (hwindow : Rv32iWindowCertificate machine coreState
      (rvMemoryMachineWith profile).init schedule)
    (progress : Rv32iRetiresTarget machine coreState schedule target) :
    Rv32iAllPrefixRefinement profile machine rel 0 coreState
      (rvMemoryMachineWith profile).init
      schedule target := by
  intro k
  rcases progress k with ⟨boundary, hboundary⟩
  rcases hwindow boundary with ⟨program, certificate⟩
  refine ⟨boundary, program, certificate, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      rv32iProgramInputs (rvMemoryMachineWith profile).init program =
          retireInputs machine.toCycleMachine coreState
            (schedulePrefix schedule boundary) :=
        certificate.retireInputs_eq.symm
      _ = schedulePrefix target k := hboundary
  · calc
      rv32iProgramState (rvMemoryMachineWith profile).init program =
          rvMemoryStateAfter profile (rvMemoryMachineWith profile).init
            (rv32iProgramInputs (rvMemoryMachineWith profile).init program) := by
        symm
        exact rvMemoryStateAfter_rv32i_program profile
          (rvMemoryMachineWith profile).init program
      _ = rvMemoryStateAfter profile (rvMemoryMachineWith profile).init
            (schedulePrefix target k) := by
        rw [← certificate.retireInputs_eq, hboundary]
  · rw [certificate.trace_refines profile, hboundary]
  · have hcycle := cycle_trace_refines
      (rvfiCycleStepRefines_toCycleStepRefines hcontract)
      coreState (rvMemoryMachineWith profile).init
      (schedulePrefix schedule boundary) hrel (by
        intro input hinput
        have hinput' : input ∈ (List.range boundary).map schedule := by
          simpa [schedulePrefix_eq_map_range] using hinput
        rcases List.mem_map.1 hinput' with ⟨n, _, rfl⟩
        exact hadmit n)
    rw [hcycle, hboundary]
  · have hstate := rvfiCycleStepRefines_stateAfter_refines machine
      (rvMemoryMachineWith profile) rel admit hcontract coreState
      (rvMemoryMachineWith profile).init
      (schedulePrefix schedule boundary) hrel (by
        intro input hinput
        have hinput' : input ∈ (List.range boundary).map schedule := by
          simpa [schedulePrefix_eq_map_range] using hinput
        rcases List.mem_map.1 hinput' with ⟨n, _, rfl⟩
        exact hadmit n)
    simpa [rvMemoryStateAfter, hboundary] using hstate

/-! The reset wrapper fixes the initial states used by the public R2 claim. -/

theorem rv32i_reset_refinement
    {State : Type} (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop) (admit : Input → Prop)
    (hcontract : RvfiCycleStepRefines machine
      (rvMemoryMachineWith profile) rel admit)
    {schedule target : Nat → Input}
    (hadmit : ∀ i, admit (schedule i))
    (hwindow : Rv32iWindowCertificate machine machine.init
      (rvMemoryMachineWith profile).init schedule)
    (progress : Rv32iRetiresTarget machine machine.init schedule target) :
    Rv32iResetRefinement profile machine rel schedule target := by
  exact rv32i_progress_refinement profile machine rel admit hcontract hcontract.1
    hadmit hwindow progress

/-! ## Stream-only projection -/

/-- Project any all-prefix certificate to the committed retirement stream and
    final architectural relation.  The decoded mixed program remains hidden
    behind each prefix certificate. -/
theorem rv32i_all_prefix_stream_refines
    {State : Type} (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop)
    {start : Nat} {coreState : State} {memoryState : RvMemoryState}
    {schedule target : Nat → Input}
    (h : Rv32iAllPrefixRefinement profile machine rel start coreState
      memoryState schedule target) :
    ∀ k, ∃ n,
      cycleTrace machine.toCycleMachine coreState
          (schedulePrefix schedule n) =
        trace (rvMemoryMachineWith profile) memoryState
          (schedulePrefix target k) ∧
      rel (rvfiStateAfter machine coreState
          (schedulePrefix schedule n))
        (rvMemoryStateAfter profile memoryState
          (schedulePrefix target k)) := by
  intro k
  rcases h k with ⟨certificate⟩
  exact ⟨certificate.boundary, certificate.cycle_trace_eq,
    certificate.state_rel⟩

/-- Project the public reset contract to the committed retirement stream and
    final architectural relation.  The decoded mixed program remains hidden
    behind the all-prefix certificate. -/
theorem rv32i_reset_stream_refines
    {State : Type} (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop) (admit : Input → Prop)
    (hcontract : RvfiCycleStepRefines machine
      (rvMemoryMachineWith profile) rel admit)
    {schedule target : Nat → Input}
    (hadmit : ∀ i, admit (schedule i))
    (hwindow : Rv32iWindowCertificate machine machine.init
      (rvMemoryMachineWith profile).init schedule)
    (progress : Rv32iRetiresTarget machine machine.init schedule target) :
    ∀ k, ∃ n,
      cycleTrace machine.toCycleMachine machine.init
          (schedulePrefix schedule n) =
        trace (rvMemoryMachineWith profile)
          (rvMemoryMachineWith profile).init (schedulePrefix target k) ∧
      rel (rvfiStateAfter machine machine.init
          (schedulePrefix schedule n))
        (rvMemoryStateAfter profile (rvMemoryMachineWith profile).init
          (schedulePrefix target k)) := by
  exact rv32i_all_prefix_stream_refines profile machine rel
    (rv32i_reset_refinement profile machine rel admit hcontract hadmit
      hwindow progress)


/-- The reset-side normalized RVFI stream contract consumed by the R2
    headline. Each target prefix has a finite typed certificate, an exact
    normalized observation trace, and the carried core-to-ISA state relation.
    The progress witness remains explicit through the premises above. -/
theorem rv32i_reset_rvfi_stream_refines
    {State : Type} (profile : PlatformProfile)
    (machine : RvfiCycleMachine State)
    (rel : State → RvMemoryState → Prop) (admit : Input → Prop)
    (hcontract : RvfiCycleStepRefines machine
      (rvMemoryMachineWith profile) rel admit)
    {schedule target : Nat → Input}
    (hadmit : ∀ i, admit (schedule i))
    (hwindow : Rv32iWindowCertificate machine machine.init
      (rvMemoryMachineWith profile).init schedule)
    (progress : Rv32iRetiresTarget machine machine.init schedule target) :
    ∀ k, ∃ n program,
      Rv32iRvfiCycleTrace machine 0 machine.init
          (rvMemoryMachineWith profile).init
          (schedulePrefix schedule n) program ∧
      normalizeRvfiTrace? 0
          (rvfiObservations machine machine.init
            (schedulePrefix schedule n)) =
        some (trace (rvMemoryMachineWith profile)
          (rvMemoryMachineWith profile).init (schedulePrefix target k)) ∧
      rel (rvfiStateAfter machine machine.init
          (schedulePrefix schedule n))
        (rvMemoryStateAfter profile (rvMemoryMachineWith profile).init
          (schedulePrefix target k)) := by
  intro k
  rcases (rv32i_reset_refinement profile machine rel admit hcontract hadmit
    hwindow progress) k with ⟨certificate⟩
  exact ⟨certificate.boundary, certificate.program, certificate.certificate,
    certificate.trace_eq, certificate.state_rel⟩

end LeanModels.Refine

#print axioms LeanModels.Refine.rv32i_cycle_trace_of_step
#print axioms LeanModels.Refine.rv32i_window_certificate_of_step
#print axioms LeanModels.Refine.rv32i_progress_refinement
#print axioms LeanModels.Refine.rv32i_reset_refinement
#print axioms LeanModels.Refine.rv32i_all_prefix_stream_refines
#print axioms LeanModels.Refine.rv32i_reset_stream_refines
#print axioms LeanModels.Refine.rv32i_reset_rvfi_stream_refines
