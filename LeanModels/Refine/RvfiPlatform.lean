import LeanModels.Refine.RvfiPorts

/-! PicoRV32's profile-aware RVFI boundary.  Payload ingestion, the printed
platform table, and the executable row predicate are kept in this one module.
The runner only supplies samples to these definitions. -/

namespace LeanModels.Refine

open LeanModels.Rv
open LeanModels.Sv
open LeanModels.Sv.Observe
open RvfiPorts

def knownInMask (mask known : ByteMask) : Bool := mask &&& known == mask

def storePayloadMatches (profile : RvfiPlatformProfile) (p : Payload)
    (width : MemW) (source : Word) : Bool :=
  (List.range 4).all fun lane =>
    if p.memWmask.toNat.testBit lane then
      let sourceLane := match profile.memory with
        | .effective => lane
        | .aligned => lane % width.bytes
      p.memWdata.extractLsb' (8 * lane) 8 = source.extractLsb' (8 * sourceLane) 8
    else true

def decodedRd : Instr → Option Reg
  | .alu _ rd _ _ => some rd
  | .mulDiv _ rd _ _ => some rd
  | .jump rd _ _ => some rd
  | .mem (.load _) _ rd _ _ => some rd
  | .system (.csr _ rd _ _) => some rd
  | _ => none

def decodedRs1 : Instr → Option Reg
  | .alu _ _ (.reg r) _ => some r
  | .mulDiv _ _ r _ => some r
  | .branch _ r _ _ => some r
  | .jump _ (.reg r) _ => some r
  | .mem _ _ _ r _ => some r
  | .system (.csr _ _ (.reg r) _) => some r
  | _ => none

def decodedRs2 : Instr → Option Reg
  | .alu _ _ _ (.reg r) => some r
  | .mulDiv _ _ _ r => some r
  | .branch _ _ r _ => some r
  | .mem (.store) _ r _ _ => some r
  | _ => none

def counterCsrAddress (address : BitVec 12) : Bool :=
  address == 0xC00#12 || address == 0xC01#12 || address == 0xC02#12 ||
  address == 0xC80#12 || address == 0xC81#12 || address == 0xC82#12

def picoCounter (i : Instr) : Bool :=
  match i with
  | .system (.csr .rs _ (.reg rs1) address) => rs1 == 0 && counterCsrAddress address
  | _ => false

/-! Printed platform table, transcribed from picorv32.v's decode list. -/
structure PicoRvfiRule where
  name : String
  legal : Instr → Bool
  encodings : List String
  clause : String

structure PicoRvfiTrapRule where
  name : String
  condition : String
  clause : String

def picorv32PlatformTable : List PicoRvfiRule := [
  { name := "rv32i", legal := fun i => match i with
      | .alu .. | .branch .. | .jump .. | .mem .. => true
      | _ => false,
    encodings := ["LUI", "AUIPC", "JAL", "JALR", "BEQ/BNE/BLT/BGE/BLTU/BGEU",
      "LB/LH/LW/LBU/LHU", "SB/SH/SW", "ADDI/SLTI/SLTIU/XORI/ORI/ANDI",
      "SLLI/SRLI/SRAI", "ADD/SUB/SLL/SLT/SLTU/XOR/SRL/SRA/OR/AND"],
    clause := "picorv32.v RV32I decode list" },
  { name := "fence", legal := fun i => match i with
      | .system .fence => true
      | _ => false,
    encodings := ["opcode 0001111, funct3 000 (FENCE)"],
    clause := "picorv32.v instr_fence, funct3=000" },
  { name := "counters", legal := picoCounter,
    encodings := ["CSRRS rd,x0,C00/C01/C02", "CSRRS rd,x0,C80/C81/C82"],
    clause := "picorv32.v counter CSRRS decode" }
]

def picorv32TrapTable : List PicoRvfiTrapRule := [
  { name := "undecodable", condition := "Fetched.decode word = none",
    clause := "RVFI document Instruction metadata; picorv32.v instr_trap" },
  { name := "disabled-extension", condition := "M or other unsupported system encoding",
    clause := "picorv32.v ENABLE_MUL and instr_trap decode" },
  { name := "misaligned-memory", condition := "half/word effective address misaligned",
    clause := "picorv32.v CATCH_MISALIGN checks" },
  { name := "misaligned-jump", condition := "jump target is not four-byte aligned",
    clause := "RV32I unprivileged ISA §2.5 and picorv32.v trap path" },
  { name := "terminal", condition := "trap = 1, halt = 1, pc_wdata = pc_rdata",
    clause := "RVFI document Control and Status Registers" }
]

/-! The table is intentionally data rather than a second decoder.  The
    executable predicates above are the shared boundary; these strings are
    the review-facing transcription of the RTL's parameter values and trap
    classes. -/
def picorv32PlatformParameters : List (String × String) := [
  ("RISCV_FORMAL_ALIGNED_MEM", "1"),
  ("CATCH_ILLINSN", "1"),
  ("CATCH_MISALIGN", "1"),
  ("ENABLE_MUL", "0"),
  ("ENABLE_DIV", "0"),
  ("ENABLE_COUNTERS", "1"),
  ("ENABLE_COUNTERS64", "1"),
  ("ENABLE_IRQ", "0")
]

def picoLegal (i : Instr) : Bool :=
  picorv32PlatformTable.any (fun rule => rule.legal i)

def effectiveAddress (p : Payload) (i : Instr) : Word :=
  match i with
  | .mem _ _ _ _ offset => p.rs1Rdata + offset
  | .jump _ base offset =>
      match base with
      | .pc => p.pcRdata + offset
      | .reg _ => p.rs1Rdata + offset
  | _ => p.pcRdata

def misaligned (p : Payload) (i : Instr) : Bool :=
  match i with
  | .mem _ .half _ _ _ => (effectiveAddress p i).extractLsb' 0 1 != 0
  | .mem _ .word _ _ _ => (effectiveAddress p i).extractLsb' 0 2 != 0
  | .jump _ _ _ => (effectiveAddress p i).extractLsb' 0 2 != 0
  | _ => false

def expectedReadMask (profile : RvfiPlatformProfile) (p : Payload) (i : Instr) : ByteMask :=
  match i with
  | .mem (.load _) width _ _ _ =>
      match profile.memory with
      | .aligned => 15
      | .effective => RvfiPlatformProfile.maskFor profile width (effectiveAddress p i)
  | _ => 0

def expectedWriteMask (profile : RvfiPlatformProfile) (p : Payload) (i : Instr) : ByteMask :=
  match i with
  | .mem .store width _ _ _ =>
      match profile.memory, width with
      | .effective, .byte => 1
      | .effective, .half => 3
      | .effective, .word => 15
      | .aligned, .byte => 1 <<< ((effectiveAddress p i).toNat % 4)
      | .aligned, .half =>
          if (effectiveAddress p i).toNat % 4 = 0 then 3 else 12
      | .aligned, .word => 15
  | _ => 0

def memoryAddressMatches (profile : RvfiPlatformProfile) (p : Payload) (i : Instr) : Bool :=
  match i with
  | .mem _ _ _ _ _ =>
      p.memAddr == profile.reportedAddress (effectiveAddress p i)
  | _ => true

def payloadMemory (p : Payload) : Memory := fun address =>
  if p.memRmask == 0 then 0
  else if address = p.memAddr then p.memRdata.extractLsb' 0 8
  else if address = p.memAddr + 1 then p.memRdata.extractLsb' 8 8
  else if address = p.memAddr + 2 then p.memRdata.extractLsb' 16 8
  else if address = p.memAddr + 3 then p.memRdata.extractLsb' 24 8
  else 0

def payloadState (p : Payload) : ArchState :=
  { regs := fun r => if r = p.rs1Addr.toFin then p.rs1Rdata
      else if r = p.rs2Addr.toFin then p.rs2Rdata else 0,
    pc := p.pcRdata }

def knownWordMatches (known : Bool) (actual expected : Word) : Bool :=
  if known then actual == expected else true

def sourceFieldsMatch (d : PayloadData) (p : Payload) (i : Instr) : Bool :=
  (match decodedRs1 i with
   | none => p.rs1Addr == 0
   | some r => p.rs1Addr.toFin == r &&
       (r != 0 || (d.rs1Known && p.rs1Rdata == 0))) &&
  (match decodedRs2 i with
   | none => p.rs2Addr == 0
   | some r => p.rs2Addr.toFin == r &&
       (r != 0 || (d.rs2Known && p.rs2Rdata == 0))) &&
  (p.rs1Addr != p.rs2Addr || p.rs1Rdata == p.rs2Rdata ||
    p.rs1Addr == 0 || p.rs2Addr == 0)

abbrev ImageWords := List (Word × Word)
/- A register entry is `none` when the architectural value is still an
   unresolved initial value.  Keeping that marker after a write is important
   because later reads of the same register must share the same resolution. -/
abbrev RegisterState := List (Reg × Option Word)

structure TraceState where
  imageWords : ImageWords := []
  registers : RegisterState := []
  previousPc : Option Word := none
  previousOrder : Option Nat := none

def lookupImageWord (words : ImageWords) (address : Word) : Option Word :=
  (words.find? (fun (a, _) => a == address)).map Prod.snd

def lookupRegister (registers : RegisterState) (r : Reg) : Option (Option Word) :=
  (registers.find? (fun (a, _) => a == r)).map Prod.snd

def setRegister (registers : RegisterState) (r : Reg) (value : Option Word) : RegisterState :=
  (r, value) :: registers.filter fun (a, _) => a != r

def sourceStateMatches (state : TraceState) (d : PayloadData) (i : Instr) : Bool :=
  let p := d.payload
  let rs1OK := match decodedRs1 i with
    | none => true
    | some r => if r == 0 then true else
      match lookupRegister state.registers r with
        | none | some none => true
        | some (some value) => d.rs1Known && p.rs1Rdata == value
  let rs2OK := match decodedRs2 i with
    | none => true
    | some r => if r == 0 then true else
      match lookupRegister state.registers r with
        | none | some none => true
        | some (some value) => d.rs2Known && p.rs2Rdata == value
  rs1OK && rs2OK

def advanceState (state : TraceState) (d : PayloadData) (i? : Option Instr) : TraceState :=
  match i? with
  | some i => match decodedRd i with
      | some rd => if rd == 0 then state else
          let value : Option Word := if d.rdKnown then some d.payload.rdWdata else none
          { state with registers := setRegister state.registers rd value }
      | none => state
  | none => state

def crossRowMatches (state : TraceState) (order : Nat) (d : PayloadData)
    (i? : Option Instr) : Bool :=
  let p := d.payload
  let orderOK := match state.previousOrder with
    | none => order = 0
    | some previous => previous + 1 = order
  let pcOK := match state.previousPc with
    | none => true
    | some previous => p.pcRdata == previous
  let imageOK := match lookupImageWord state.imageWords p.pcRdata with
    | some word => word == p.insn
    | none => false
  let sourcesOK := match i? with
    | none => p.trap == 1
    | some i => sourceStateMatches state d i
  orderOK && pcOK && imageOK && sourcesOK

def addImageWord (words : ImageWords) (address value : Word) : Option ImageWords :=
  match lookupImageWord words address with
  | some old => if old == value then some words else none
  | none => some ((address, value) :: words)

def sourceStateMayBeUnknown (state : TraceState) (i : Instr) : Bool :=
  let rs1Unknown := match decodedRs1 i with
    | none | some 0 => false
    | some r => match lookupRegister state.registers r with
        | none | some none => true
        | some (some _) => false
  let rs2Unknown := match decodedRs2 i with
    | none | some 0 => false
    | some r => match lookupRegister state.registers r with
        | none | some none => true
        | some (some _) => false
  rs1Unknown || rs2Unknown

def knownSourceValue (state : TraceState) (p : Payload) : Src1 → Option Word
  | .pc => some p.pcRdata
  | .reg r =>
      if r == 0 then some 0
      else match lookupRegister state.registers r with
        | some (some value) => some value
        | none | some none => none

def knownSource2Value (state : TraceState) : Src2 → Option Word
  | .imm value => some value
  | .reg r =>
      if r == 0 then some 0
      else match lookupRegister state.registers r with
        | some (some value) => some value
        | none | some none => none

def sameUnknownRegister (state : TraceState) (left : Src1) (right : Src2) : Bool :=
  match left, right with
  | .reg r1, .reg r2 =>
      r1 == r2 && sourceStateMayBeUnknown state (.alu .add 0 left right)
  | _, _ => false

/-! A known writeback may be reported while an operand is unresolved only when
    the ISA expression is constant for every resolution of that operand.  The
    cases below are the absorbing identities of the RV32I/M operations and the
    equal-operand identities.  Every other unresolved expression remains
    x-aware, so a fully-known writeback is rejected rather than accepted from
    one arbitrary representative value. -/
def writebackIndependentOfUnknown (state : TraceState) (p : Payload) (i : Instr) : Bool :=
  match i with
  | .alu op _ src1 src2 =>
      let v1 := knownSourceValue state p src1
      let v2 := knownSource2Value state src2
      match op with
      | .and =>
          (match v1 with | some value => value == 0 | none => false) ||
          (match v2 with | some value => value == 0 | none => false)
      | .or =>
          (match v1 with | some value => value == BitVec.allOnes 32 | none => false) ||
          (match v2 with | some value => value == BitVec.allOnes 32 | none => false)
      | .sll | .srl | .sra =>
          match v1 with | some value => value == 0 | none => false
      | .sub | .xor | .slt | .sltu => sameUnknownRegister state src1 src2
      | .add => false
  | .mulDiv op _ rs1 rs2 =>
      let v1 := match lookupRegister state.registers rs1 with
        | some (some value) => some value
        | none | some none => none
      let v2 := match lookupRegister state.registers rs2 with
        | some (some value) => some value
        | none | some none => none
      match op with
      | .mul | .mulh | .mulhsu | .mulhu =>
          (match v1 with | some value => value == 0 | none => false) ||
          (match v2 with | some value => value == 0 | none => false)
      | .div | .divu | .rem | .remu => false
  | .jump .. => true
  | _ => false

def dataFieldsMatch (profile : RvfiPlatformProfile) (d : PayloadData) (i : Instr) : Bool :=
  let p := d.payload
  let readMask := expectedReadMask profile p i
  let writeMask := expectedWriteMask profile p i
  let readKnownOK := knownInMask readMask d.memRKnown
  let readOK := p.memRmask != 0 && p.memRmask == readMask && readKnownOK
  let writeKnownOK := if d.rs2Known then knownInMask writeMask d.memWKnown else true
  let writeOK := p.memWmask != 0 && p.memWmask == writeMask && writeKnownOK
  match i with
  | .mem (.load _) _ _ _ _ => readOK && p.memWmask == 0
  | .mem (.store) width _ _ _ =>
      writeOK && p.memRmask == 0 &&
      (if d.rs2Known then storePayloadMatches profile p width p.rs2Rdata else true)
  | _ => p.memRmask == 0 && p.memWmask == 0

def writesMatch (state : TraceState) (d : PayloadData) (p : Payload) (i : Instr)
    (post : ArchState) : Bool :=
  match decodedRd i with
  | none => p.rdAddr == 0 && d.rdKnown && p.rdWdata == 0
  | some rd => p.rdAddr.toFin == rd &&
      (rd == 0 && d.rdKnown && p.rdWdata == 0 ||
       rd != 0 &&
         if sourceStateMayBeUnknown state i then
           if writebackIndependentOfUnknown state p i then
             d.rdKnown && p.rdWdata == post.readReg rd
           else !d.rdKnown
         else d.rdKnown && p.rdWdata == post.readReg rd)

def counterRowAccepts (profile : RvfiPlatformProfile) (d : PayloadData) (i : Instr) : Bool :=
  let p := d.payload
  profile.counterReadsUnconstrained && picoCounter i && p.trap == 0 && p.halt == 0 && p.intr == 0 &&
    p.memRmask == 0 && p.memWmask == 0 &&
    match i with
    | .system (.csr .rs rd (.reg rs1) _address) =>
        rs1 == 0 && d.rs1Known && p.rs1Addr == 0 && p.rs1Rdata == 0 &&
        p.rdAddr.toFin == rd &&
        (rd != 0 || (d.rdKnown && p.rdWdata == 0))
    | _ => false

def picoTrapRow (profile : RvfiPlatformProfile) (d : PayloadData) (i? : Option Instr) : Bool :=
  let p := d.payload
  p.trap == 1 && profile.trapHalt && p.halt == 1 && p.pcWdata == p.pcRdata &&
    p.intr == 0 &&
    p.rdAddr == 0 && d.rdKnown && p.rdWdata == 0 &&
    match i? with
    | none => p.memRmask == 0 && p.memWmask == 0
    | some i =>
        (!picoLegal i || misaligned p i) &&
        memoryAddressMatches profile p i && dataFieldsMatch profile d i

namespace RvfiBoundary

def acceptsInState (profile : RvfiPlatformProfile) (traceState : TraceState)
    (d : PayloadData) : Bool :=
  let p := d.payload
  let i? := Fetched.decode (.word p.insn)
  match d.toObservationFor? profile with
  | none => false
  | some _ =>
    if picoTrapRow profile d i? then true
    else if p.trap == 1 || p.halt == 1 then false
    else
      match i? with
      | none => false
      | some i =>
          if counterRowAccepts profile d i then
            p.pcWdata == p.pcRdata + 4 && sourceFieldsMatch d p i
          else
            let state := payloadState p
            let input : Input := { fetched := .word p.insn, memory := payloadMemory p, irq := 0 }
            let (post, effects) := isaStepWith cv32e40pProfile state input.memory input.fetched input.irq
            picoLegal i && !misaligned p i && sourceFieldsMatch d p i &&
            memoryAddressMatches profile p i &&
            p.pcWdata == post.pc && dataFieldsMatch profile d i &&
            writesMatch traceState d p i post && effects.trap == none && p.halt == 0

def accepts (profile : RvfiPlatformProfile) (d : PayloadData) : Bool :=
  acceptsInState profile {} d

def acceptsStep (profile : RvfiPlatformProfile) (state : TraceState)
    (order : Nat) (d : PayloadData) : Option TraceState :=
  let p := d.payload
  let i? := Fetched.decode (.word p.insn)
  if !crossRowMatches state order d i? then none
  else if !acceptsInState profile state d then none
  else some { (advanceState state d i?) with
    previousPc := some p.pcWdata
    previousOrder := some order }

theorem acceptsStep_some_boundary (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData) (next : TraceState)
    (h : acceptsStep profile state order d = some next) :
    next.previousPc = some d.payload.pcWdata ∧
      next.previousOrder = some order := by
  simp only [acceptsStep] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases h
      exact ⟨rfl, rfl⟩

theorem acceptsStep_some_checks (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData) (next : TraceState)
    (h : acceptsStep profile state order d = some next) :
    crossRowMatches state order d (Fetched.decode (.word d.payload.insn)) = true ∧
      acceptsInState profile state d = true := by
  simp only [acceptsStep] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp_all

theorem acceptsStep_some_advance (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData) (next : TraceState)
    (h : acceptsStep profile state order d = some next) :
    next = { (advanceState state d (Fetched.decode (.word d.payload.insn))) with
      previousPc := some d.payload.pcWdata
      previousOrder := some order } := by
  simp only [acceptsStep] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · cases h
      rfl

def acceptsTraceState (profile : RvfiPlatformProfile) (state : TraceState)
    (order : Nat) : List PayloadData → Option TraceState
  | [] => some state
  | row :: rows => do
      let next ← acceptsStep profile state order row
      acceptsTraceState profile next (order + 1) rows

def acceptsTrace (profile : RvfiPlatformProfile) (state : TraceState)
    (order : Nat) : List PayloadData → Bool
  | [] => true
  | row :: rows =>
      match acceptsStep profile state order row with
      | none => false
      | some next => acceptsTrace profile next (order + 1) rows

theorem acceptsTrace_cons_of_true (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData)
    (rows : List PayloadData)
    (h : acceptsTrace profile state order (d :: rows) = true) :
    ∃ next,
      acceptsStep profile state order d = some next ∧
      acceptsTrace profile next (order + 1) rows = true := by
  simp only [acceptsTrace] at h
  cases hs : acceptsStep profile state order d with
  | none => simp [hs] at h
  | some next =>
      simp [hs] at h
      exact ⟨next, rfl, h⟩

theorem acceptsTrace_true_iff_state (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (rows : List PayloadData) :
    acceptsTrace profile state order rows = true ↔
      ∃ next, acceptsTraceState profile state order rows = some next := by
  induction rows generalizing state order with
  | nil =>
      simp [acceptsTrace, acceptsTraceState]
  | cons row rows ih =>
      constructor
      · intro h
        rcases acceptsTrace_cons_of_true profile state order row rows h with
          ⟨mid, hstep, hrest⟩
        obtain ⟨next, hnext⟩ := (ih mid (order + 1)).mp hrest
        refine ⟨next, ?_⟩
        simp [acceptsTraceState, hstep, hnext]
      · rintro ⟨next, hnext⟩
        simp only [acceptsTraceState] at hnext
        cases hs : acceptsStep profile state order row with
        | none => simp [hs] at hnext
        | some mid =>
            have hrest : acceptsTrace profile mid (order + 1) rows = true :=
              (ih mid (order + 1)).mpr (by
                refine ⟨next, ?_⟩
                simpa [hs] using hnext)
            simp [acceptsTrace, hs, hrest]

theorem acceptsTraceState_some_previousOrder
    (profile : RvfiPlatformProfile) (state : TraceState) (order : Nat)
    (rows : List PayloadData) (next : TraceState)
    (hrows : rows ≠ [])
    (h : acceptsTraceState profile state order rows = some next) :
    next.previousOrder = some (order + rows.length - 1) := by
  induction rows generalizing state order next with
  | nil => contradiction
  | cons row rows ih =>
      cases rows with
      | nil =>
          cases hs : acceptsStep profile state order row with
          | none =>
              have h' := h
              simp only [acceptsTraceState] at h'
              rw [hs] at h'
              simp at h'
          | some mid =>
              have hnext : next = mid := by
                have h' := h
                simp only [acceptsTraceState] at h'
                rw [hs] at h'
                simpa using h'.symm
              subst next
              exact (acceptsStep_some_boundary profile state order row mid hs).2
      | cons tail rest =>
          cases hs : acceptsStep profile state order row with
          | none =>
              have h' := h
              simp only [acceptsTraceState] at h'
              rw [hs] at h'
              simp at h'
          | some mid =>
              have htail : acceptsTraceState profile mid (order + 1) (tail :: rest) = some next := by
                have h' := h
                simp only [acceptsTraceState] at h'
                rw [hs] at h'
                change (acceptsStep profile mid (order + 1) tail).bind
                  (fun next => acceptsTraceState profile next (order + 1 + 1) rest) = some next
                exact h'
              have hprev := ih mid (order + 1) next (List.cons_ne_nil tail rest) htail
              rw [hprev]
              simp only [List.length_cons]
              congr 1
              omega

theorem acceptsTrace_cons_iff (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData)
    (rows : List PayloadData) :
    acceptsTrace profile state order (d :: rows) = true ↔
      ∃ next,
        acceptsStep profile state order d = some next ∧
        acceptsTrace profile next (order + 1) rows = true := by
  constructor
  · exact acceptsTrace_cons_of_true profile state order d rows
  · rintro ⟨next, hstep, hrest⟩
    simp [acceptsTrace, hstep, hrest]

theorem acceptsInState_observation (profile : RvfiPlatformProfile)
    (state : TraceState) (d : PayloadData)
    (h : acceptsInState profile state d = true) :
    ∃ row, d.toObservationFor? profile = some row := by
  unfold acceptsInState at h
  cases hobs : d.toObservationFor? profile with
  | none => simp [hobs] at h
  | some row => exact ⟨row, rfl⟩

theorem acceptsTrace_cons_observation (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData)
    (rows : List PayloadData)
    (h : acceptsTrace profile state order (d :: rows) = true) :
    ∃ next row,
      acceptsStep profile state order d = some next ∧
      d.toObservationFor? profile = some row ∧
      acceptsTrace profile next (order + 1) rows = true := by
  rcases acceptsTrace_cons_of_true profile state order d rows h with
    ⟨next, hstep, hrest⟩
  have hchecks := acceptsStep_some_checks profile state order d next hstep
  rcases acceptsInState_observation profile state d hchecks.2 with ⟨row, hrow⟩
  exact ⟨next, row, hstep, hrow, hrest⟩

theorem acceptsTrace_cons_observation_sound (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (d : PayloadData)
    (rows : List PayloadData)
    (h : acceptsTrace profile state order (d :: rows) = true) :
    ∃ next row,
      acceptsStep profile state order d = some next ∧
      d.toObservationFor? profile = some row ∧
      row.valid = true ∧
      row = d.payload.toObservation ∧
      row.wellFormedBFor profile = true ∧
      acceptsTrace profile next (order + 1) rows = true := by
  rcases acceptsTrace_cons_observation profile state order d rows h with
    ⟨next, row, hstep, hrow, hrest⟩
  have hsound := Payload.toObservationFor?_sound profile d.payload row
    (by simpa [PayloadData.toObservationFor?] using hrow)
  exact ⟨next, row, hstep, hrow, hsound.1, hsound.2.1, hsound.2.2, hrest⟩

theorem acceptsTrace_all_observations (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (rows : List PayloadData)
    (h : acceptsTrace profile state order rows = true) :
    ∀ d ∈ rows, ∃ row, d.toObservationFor? profile = some row := by
  revert h
  induction rows generalizing state order with
  | nil =>
      intro h d hd
      simp at hd
  | cons head rows ih =>
      intro h
      intro d' hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases acceptsTrace_cons_observation profile state order d' rows h with
          ⟨next, row, _, hrow, _⟩
        exact ⟨row, hrow⟩
      · rcases acceptsTrace_cons_of_true profile state order head rows h with
          ⟨next, _, hrest⟩
        exact ih next (order + 1) hrest d' hd

theorem acceptsTrace_all_observations_sound (profile : RvfiPlatformProfile)
    (state : TraceState) (order : Nat) (rows : List PayloadData)
    (h : acceptsTrace profile state order rows = true) :
    ∀ d ∈ rows, ∃ row,
      d.toObservationFor? profile = some row ∧
      row.valid = true ∧
      row = d.payload.toObservation ∧
      row.wellFormedBFor profile = true := by
  revert h
  induction rows generalizing state order with
  | nil =>
      intro h d hd
      simp at hd
  | cons head rows ih =>
      intro h
      intro d' hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases acceptsTrace_cons_observation_sound profile state order d' rows h with
          ⟨next, row, _, hrow, hvalid, hpayload, hwell, _⟩
        exact ⟨row, hrow, hvalid, hpayload, hwell⟩
      · rcases acceptsTrace_cons_of_true profile state order head rows h with
          ⟨next, _, hrest⟩
        exact ih next (order + 1) hrest d' hd

/-- The effective profile preserves the retained proof-side decoder on every
    non-trapping row.  The aligned/trapping and counter choices are the only
    profile-specific classes. -/
theorem effectiveProfile_conservative (p : Payload)
    (htrap : p.trap = 0) (hhalt : p.halt = 0) (hintr : p.intr = 0) :
    p.toObservationFor? rvfiEffectiveProfile = p.toObservation? :=
  Payload.toObservationFor?_effective_of_clear p htrap hhalt hintr

theorem effectiveProfile_conservative_iff (d : PayloadData) (o : RvfiObservation)
    (htrap : d.payload.trap = 0) (hhalt : d.payload.halt = 0)
    (hintr : d.payload.intr = 0) :
    (d.toObservationFor? rvfiEffectiveProfile = some o) ↔
      (d.payload.toObservation? = some o) := by
  rw [PayloadData.toObservationFor?,
    Payload.toObservationFor?_effective_of_clear d.payload htrap hhalt hintr]

end RvfiBoundary

end LeanModels.Refine

#print axioms LeanModels.Refine.RvfiBoundary.effectiveProfile_conservative
#print axioms LeanModels.Refine.RvfiBoundary.acceptsStep_some_boundary
#print axioms LeanModels.Refine.RvfiBoundary.acceptsStep_some_checks
#print axioms LeanModels.Refine.RvfiBoundary.acceptsStep_some_advance
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTrace_cons_of_true
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTrace_true_iff_state
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTraceState_some_previousOrder
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTrace_cons_iff
#print axioms LeanModels.Refine.RvfiBoundary.acceptsInState_observation
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTrace_cons_observation
#print axioms LeanModels.Refine.RvfiBoundary.acceptsTrace_cons_observation_sound
