import LeanModels.Refine.RvfiPlatform
import LeanModels.Refine.RvfiPorts
import LeanModels.Refine.RvfiAddiProgram
import Examples.«system-verilog».cores.picorv32.input_drive_core
import Examples.«system-verilog».cores.picorv32.rvfi_core_adapter

/-! # PicoRV32 ISA-side image replay

The loaded PicoRV32 theorem is intentionally absent until canonical E admits
the pinned design.  This module retains only the ISA-side reference frame and
its shared RVFI boundary replay, so the receipt cannot be mistaken for an RTL
refinement theorem. -/

namespace Examples.«system-verilog».cores.picorv32.AddiRefinement

open LeanModels.Rv LeanModels.Refine LeanModels.Refine.RvfiPorts
open LeanModels.Sv LeanModels.Sv.Kernel
open LeanModels.Sv.Observe
open Examples.«system-verilog».cores.picorv32.rvfi_core_adapter

set_option autoImplicit false

/-- The byte addresses protected by the program. A store is admissible only
if every byte it actually writes is outside the region, including at wraparound. -/
def storeOutside (code : Word → Bool) (addr : Word) (w : MemW) : Bool :=
  (List.range w.bytes).all fun i => !(code (addr + BitVec.ofNat 32 i))

def codeWord (code : Word → Bool) (pc : Word) : Bool :=
  code pc && code (pc + 1) && code (pc + 2) && code (pc + 3)

/-- A store outside the region preserves each protected byte. -/
theorem storeVal_preserves_code (image : Memory) (code : Word → Bool) (addr data a : Word)
    (w : MemW) (h : storeOutside code addr w) (ha : code a) :
    storeVal image w addr data a = image a := by
  dsimp only [storeVal]
  split <;> rename_i hoff
  · simp [storeOutside, List.all_eq_true] at h
    have hh := h (a - addr).toNat hoff
    have he : addr + BitVec.ofNat 32 (a - addr).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [he, ha] at hh
    contradiction
  · rfl

/-- Reference state at a retirement boundary. Only x0 is defined by reset
at the pinned parameters (STACKADDR is all ones, REGS_INIT_ZERO is zero). -/
structure ReferenceState where
  arch : ArchState
  ram : Memory
  initialized : List Reg

def ReferenceState.reset (image : Memory) (regs : Reg → Word) : ReferenceState :=
  ⟨{ pc := 0, regs := fun r => if r == 0 then 0 else regs r }, image, [0]⟩

/-- Register operands mentioned by the existing decoder. The first R2 fragment
admits the base integer arithmetic, branch, jump and aligned memory families. -/
private def regAccess (i : Instr) : Option (List Reg × Option Reg) :=
  let left : Src1 → List Reg := fun | .reg r => [r] | .pc => []
  let right : Src2 → List Reg := fun | .reg r => [r] | .imm _ => []
  match i with
  | .alu _ rd a b => some (left a ++ right b, some rd)
  | .jump rd base _ => some (left base, some rd)
  | .branch _ r1 r2 _ => some ([r1, r2], none)
  | .mem (.load _) _ rd r1 _ => some ([r1], some rd)
  | .mem .store _ r2 r1 _ => some ([r1, r2], none)
  | .mulDiv .. | .system .. => none

private def allowedAccess (code : Word → Bool) : Option MemEffect → Bool
  | some (.read a w) => a.toNat % w.bytes == 0
  | some (.write a w _) => a.toNat % w.bytes == 0 && storeOutside code a w
  | none => true

/-- Fetch and execute the reference from its own byte memory. The ISA determines
its instruction, operands, branch outcome, and next PC independently of the core. -/
def referenceStep (profile : PlatformProfile) (code : Word → Bool)
    (s : ReferenceState) : Option ReferenceState := do
  let pc := s.arch.pc
  guard (pc.toNat % 4 == 0 && codeWord code pc)
  let word := loadVal s.ram .word false pc
  let inst ← Fetched.decode (.word word)
  let (reads, rd) ← regAccess inst
  guard (reads.all (s.initialized.contains ·))
  let (arch, eff) := isaStepWith profile s.arch s.ram (.word word) 0
  guard (eff.trap.isNone && arch.pc.toNat % 4 == 0)
  guard (allowedAccess code eff.mem)
  return { arch, ram := applyMemEffect s.ram eff.mem,
           initialized := rd.elim s.initialized (fun r => s.initialized.insert r) }

def referenceAt (profile : PlatformProfile) (code : Word → Bool)
    (s : ReferenceState) : Nat → Option ReferenceState
  | 0 => some s
  | n+1 => (referenceAt profile code s n).bind (referenceStep profile code)

/-- An admitted reference step can only fetch from the protected image.  The
    alignment and four-byte image guard are part of `referenceStep` itself,
    so a loaded-core fetch-tie proof can consume this fact without replaying
    the step definition. -/
theorem referenceStep_fetches_code (profile : PlatformProfile) (code : Word → Bool)
    {s t : ReferenceState} (hs : referenceStep profile code s = some t) :
    codeWord code s.arch.pc = true := by
  simp [referenceStep, Option.bind_eq_some_iff] at hs
  rcases hs.1 with ⟨w, hguard⟩
  have hguard' : s.arch.pc.toNat % 4 = 0 ∧ codeWord code s.arch.pc = true := by
    by_cases hcond : s.arch.pc.toNat % 4 = 0 ∧ codeWord code s.arch.pc = true
    · exact hcond
    · have hfalse : guard False = none := rfl
      have hguardFalse : guard False = some w := by simpa [hcond] using hguard
      rw [hfalse] at hguardFalse
      cases hguardFalse
  exact hguard'.2

/-- Every nonempty admitted reference prefix exposes the state and fetch guard
    of its final step.  This is the prefix-shaped form consumed by an R2
    fetch-tie invariant. -/
theorem referenceAt_last_fetches_code (profile : PlatformProfile) (code : Word → Bool)
    (initial : ReferenceState) {n : Nat} {s : ReferenceState}
    (hs : referenceAt profile code initial (n + 1) = some s) :
    ∃ mid,
      referenceAt profile code initial n = some mid ∧
      codeWord code mid.arch.pc = true ∧
      referenceStep profile code mid = some s := by
  simp [referenceAt, Option.bind_eq_some_iff] at hs
  rcases hs with ⟨mid, hmid, hstep⟩
  exact ⟨mid, hmid, referenceStep_fetches_code profile code hstep, hstep⟩

private theorem apply_access_preserves (code : Word → Bool) (mem : Memory)
    (effect : Option MemEffect) (h : allowedAccess code effect = true) (a : Word) (ha : code a) :
    applyMemEffect mem effect a = mem a := by
  cases effect with
  | none => rfl
  | some e =>
    cases e with
    | read => rfl
    | write addr w data =>
      exact storeVal_preserves_code mem code addr data a w (Bool.and_eq_true_iff.mp h).2 ha

theorem referenceStep_preserves_code (profile : PlatformProfile) (code : Word → Bool)
    {s t : ReferenceState} (hs : referenceStep profile code s = some t) (a : Word) (ha : code a) :
    t.ram a = s.ram a := by
  simp [referenceStep, Option.bind_eq_some_iff, guard] at hs
  obtain ⟨_, _, _, _, _, _, _, _, hallowed, rfl⟩ := hs
  exact apply_access_preserves code s.ram _ hallowed a ha

/-- A successful reference step never forgets a register that was already
 initialized.  The loaded-core invariant can therefore thread the definite
 register set across the independent ISA replay. -/
theorem referenceStep_preserves_initialized (profile : PlatformProfile)
    (code : Word → Bool) {s t : ReferenceState}
    (hs : referenceStep profile code s = some t) (r : Reg)
    (hr : s.initialized.contains r = true) :
    t.initialized.contains r = true := by
  have hr' : r ∈ s.initialized := (List.contains_iff_mem).mp hr
  simp [referenceStep, Option.bind_eq_some_iff, guard] at hs
  obtain ⟨_, _, _, _, rd, _, _, _, _, hret⟩ := hs
  rw [← hret]
  cases rd <;> simp [hr']

/-- Every protected byte keeps its original value throughout an arbitrary
admitted prefix, including stores whose byte offsets wrap at 32 bits. -/
theorem referenceAt_preserves_code (profile : PlatformProfile) (code : Word → Bool)
    (initial : ReferenceState) {n : Nat} {s : ReferenceState}
    (hs : referenceAt profile code initial n = some s) (a : Word) (ha : code a) :
    s.ram a = initial.ram a := by
  induction n generalizing s with
  | zero =>
    cases hs
    rfl
  | succ n ih =>
    obtain ⟨mid, hp, ht⟩ := Option.bind_eq_some_iff.mp hs
    exact (referenceStep_preserves_code profile code ht a ha).trans (ih hp)

/-- Every admitted reference prefix preserves the registers initialized at its
    start.  This is the prefix form used by the loaded-core invariant. -/
theorem referenceAt_preserves_initialized (profile : PlatformProfile)
    (code : Word → Bool) (initial : ReferenceState) {n : Nat}
    {s : ReferenceState} (hs : referenceAt profile code initial n = some s)
    (r : Reg) (hr : initial.initialized.contains r = true) :
    s.initialized.contains r = true := by
  induction n generalizing s with
  | zero =>
      cases hs
      exact hr
  | succ n ih =>
      obtain ⟨mid, hp, ht⟩ := Option.bind_eq_some_iff.mp hs
      exact referenceStep_preserves_initialized profile code ht r (ih hp)

/-- A successful step initializes the destination register selected by the
    decoded instruction. -/
theorem referenceStep_initializes_destination (profile : PlatformProfile)
    (code : Word → Bool) {s t : ReferenceState} (inst : Instr)
    (reads : List Reg) (rd : Reg)
    (hs : referenceStep profile code s = some t)
    (hdecode : Fetched.decode (.word (loadVal s.ram .word false s.arch.pc)) = some inst)
    (haccess : regAccess inst = some (reads, some rd)) :
    t.initialized.contains rd = true := by
  simp [referenceStep, Option.bind_eq_some_iff, guard] at hs
  obtain ⟨_, inst', hdecode', reads', rd', _, _, _, _, hret⟩ := hs
  have hdecode'' : inst = inst' := by simpa [hdecode] using hdecode'
  have hinst : inst' = inst := hdecode''.symm
  subst inst'
  have hpair : (reads', rd') = (reads, some rd) :=
    Option.some.inj (by rw [← haccess, ← ‹regAccess inst = some (reads', rd')›])
  cases hpair
  rw [← hret]
  simp

#print axioms referenceAt_preserves_code
#print axioms referenceStep_fetches_code
#print axioms referenceAt_last_fetches_code
#print axioms referenceStep_preserves_initialized
#print axioms referenceAt_preserves_initialized
#print axioms referenceStep_initializes_destination

/-! ## Loaded-core ADDI certificate

This is the first theorem whose executor is tied to the loaded PicoRV32
constructor.  The two RTL obligations remain explicit: `hloaded` names the
successful canonical-E admission, while `hstep` is the all-state, all-input
cycle invariant that the loaded-core proof must establish.  The conclusion
then combines the adapter's successful executor run with the existing
input-aware `AddiRvfiCycleTrace` certificate.  No finite trace or alternate
instruction dispatcher is introduced here.
-/

theorem picorv32_loaded_addi_certificate
    (profile : PlatformProfile)
    {machine : RvfiCycleMachine CoreMemState}
    {memory : Memory} {start : Nat} {coreState : CoreMemState}
    {state : ArchState} {cycles : List Input}
    {program : List AddiInstruction}
    (d : CoreMemDesign) (initial : CoreMemState)
    (entryOf : Input → SvState)
    (hloaded : picorv32_core_mem = .ok d)
    (hinit : initial = machine.init)
    (hstep : ∀ (s : CoreMemState) (input : Input),
      rvfiStep d s (entryOf input) = .ok (machine.step s input))
    (certificate : AddiRvfiCycleTrace machine memory start coreState state
      cycles program) :
    picorv32_core_mem = .ok d ∧
      runRvfiExecutor (rvfiExecutor d initial entryOf) coreState cycles =
        .ok (rvfiStateAfter machine coreState cycles,
          rvfiObservations machine coreState cycles) ∧
      normalizeRvfiTrace? start
          (rvfiObservations machine coreState cycles) =
        some (trace (rvMemoryMachineWith profile)
          { arch := state, memory := memory }
          (retireInputs machine.toCycleMachine coreState cycles)) := by
  refine ⟨hloaded, ?_, ?_⟩
  · apply runRvfiExecutor_eq_cycleMachine
    · apply RvfiExecutor.refines_of_step
      · simpa [rvfiExecutor] using hinit
      · intro s input
        simpa [rvfiExecutor] using hstep s input
  · exact certificate.trace_refines profile

#print axioms picorv32_loaded_addi_certificate

-- A protected byte at zero is reached by a word store from the last byte.
#guard !storeOutside (· == 0) 0xffffffff .word
#guard storeOutside (· == 0) 0xffffffff .byte

-- The first ADDI writes its previously uninitialized destination with -1.
-- This inhabited reference prefix protects all four instruction bytes.
#guard (referenceStep ⟨.retireFirst⟩ (fun a => a.toNat < 4)
  (ReferenceState.reset (storeVal (fun _ => 0) .word 0 0xfff00593) (fun _ => 13))).any
  (fun post => post.arch.pc == 4 && post.arch.readReg 11 == 0xffffffff && post.initialized.contains 11)

/-- LUI and ADDI x?,x0 share a semantic ALU node. Identify the
instruction class with the ISA decoder's encoding table. -/
def isAddi (word : Word) : Bool :=
  (decodeTable.find? (·.matches word)).any (·.mnemonic == "addi")

-- LUI's semantic node also uses add with x0 and an immediate.
#guard !isAddi 0x123455b7

-- ADDI x11,x1,-1 has an uninitialized source even if the arbitrary
-- representative at reset happens to equal a known integer.
#guard (referenceStep ⟨.retireFirst⟩ (fun a => a.toNat < 4)
  (ReferenceState.reset (storeVal (fun _ => 0) .word 0 0xfff08593) (fun _ => 13))).isNone

/-- Compare every retirement's order, instruction and PCs against the image
and the independent ISA step. For ADDI, the exact port decoder must succeed.
RVFI reports a nonzero rd even on idempotent writes, and reports zero at x0
even when the discarded sum was nonzero. -/
def retirementAgrees (image : Memory) (before after : ReferenceState)
    (order : Nat) (ports : PortSample) : Bool := Id.run do
  let pc := before.arch.pc
  let word := loadVal image .word false pc
  unless readBits 1 ports "rvfi_valid" == some 1 &&
      readBits 64 ports "rvfi_order" == some (BitVec.ofNat 64 order) &&
      readBits 1 ports "rvfi_trap" == some 0 && readBits 1 ports "rvfi_halt" == some 0 &&
      readBits 1 ports "rvfi_intr" == some 0 &&
      readBits 32 ports "rvfi_insn" == some word &&
      readBits 32 ports "rvfi_pc_rdata" == some pc &&
      readBits 32 ports "rvfi_pc_wdata" == some after.arch.pc do return false
  unless isAddi word do return true
  match Fetched.decode (.word word), RvfiPorts.decode "rvfi_" ports with
  | some (.alu .add rd (.reg rs1) (.imm _)), some row =>
      return row.rs1Addr == rs1 && row.rs1Rdata == before.arch.readReg rs1 &&
        row.rdAddr == rd && row.rdWdata == after.arch.readReg rd &&
        row.memRmask == 0 && row.memWmask == 0
  | _, _ => return false

/-- A successful retirement row reports the instruction word fetched from the
    reference image at the retiring PC. -/
theorem retirementAgrees_fetches_image
    (image : Memory) (before after : ReferenceState)
    (order : Nat) (ports : PortSample)
    (h : retirementAgrees image before after order ports = true) :
    readBits 32 ports "rvfi_insn" = some (loadVal image .word false before.arch.pc) := by
  simp only [retirementAgrees, Id.run] at h
  split at h <;> simp_all

/-- A successful retirement row also ties both reported PCs to the reference
    transition that produced the row. -/
theorem retirementAgrees_pc_fields
    (image : Memory) (before after : ReferenceState)
    (order : Nat) (ports : PortSample)
    (h : retirementAgrees image before after order ports = true) :
    readBits 32 ports "rvfi_pc_rdata" = some before.arch.pc ∧
      readBits 32 ports "rvfi_pc_wdata" = some after.arch.pc := by
  simp only [retirementAgrees, Id.run] at h
  split at h <;> simp_all


/-- The cross-row replay obligation consumed by the RV32UI receipt.  It is
parameterized by the image discovered from the instruction bus and uses the
sole profile-aware boundary, including the ISA step and platform contract. -/
def imageReplayObligation (rows : List PayloadData) (image : ImageWords) : Prop :=
  RvfiBoundary.acceptsTrace picorv32RvfiProfile
    { imageWords := image } 0 rows = true

#print axioms retirementAgrees_fetches_image
#print axioms retirementAgrees_pc_fields

end Examples.«system-verilog».cores.picorv32.AddiRefinement
