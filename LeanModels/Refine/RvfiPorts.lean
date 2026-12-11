import LeanModels.Sv.Observe
import LeanModels.Refine.Rvfi

/-!
# A partial RV32 RVFI port decoder

**Status: observation adapter for E, not an execution semantics.** This reads
one ordinary RVFI channel (`NRET = 1`, `ILEN = XLEN = 32`) from trusted port
samples. Names are the supplied `portPrefix` followed by the standard field name.
There is no source parsing, instruction decoding, or inferred trap cause.

Contract: YosysHQ/riscv-formal, c992aa61fdfe0846c5ed90324c596202a1c69b76,
`docs/source/rvfi.rst`, instruction metadata, integer registers, PC and memory.
Only known-invalid cycles ignore payloads. A valid cycle requires exact port
widths and fully known payloads, including unused payloads (a conservative
decode boundary). No x/z bit is converted to zero. Trap, halt and handler-entry
rows refuse: RVFI has no cause port, and `intr` marks handler entry rather than
encoding an interrupt cause. The existing RV32 canonical-mask/machine-mode
guard is reused. Aligned-memory, rollback and other RVFI extensions are outside
this adapter's contract.
-/

namespace LeanModels.Refine.RvfiPorts

open LeanModels.Rv LeanModels.Sv LeanModels.Sv.Observe

set_option autoImplicit false

/-- Exact-width, fully known port read. `cast` changes only the width proof;
it cannot narrow, extend, or otherwise alter the vector. -/
def readBits (width : Nat) (sample : PortSample) (name : String) : Option (BitVec width) := do
  let value ← sample.read name
  if h : value.width = width then
    return (← value.known?).cast h
  else none

/-- Successful reads retain the source width and its known-vector value. -/
theorem readBits_eq_some_iff (width : Nat) (sample : PortSample) (name : String)
    (bits : BitVec width) :
    readBits width sample name = some bits ↔
      ∃ (value : LVec) (h : value.width = width),
        sample.read name = some value ∧ value.allKnown = true ∧
        (BitVec.ofNat value.width value.toNat).cast h = bits := by
  unfold readBits
  cases hread : sample.read name with
  | none => simp
  | some value =>
      by_cases hw : value.width = width
      · cases hk : value.allKnown <;> simp [hw, LVec.known?, hk]
      · simp [hw]

/-- An arbitrary known vector reads back without truncation. -/
theorem readBits_ofBitVec {width : Nat} (sample : PortSample) (name : String)
    (bits : BitVec width) (hread : sample.read name = some (.ofBitVec bits)) :
    readBits width sample name = some bits := by
  rw [readBits_eq_some_iff]
  refine ⟨.ofBitVec bits, ?_, hread, ?_, ?_⟩
  · exact LVec.width_ofNat _ _
  · exact LVec.allKnown_ofNat _ _
  · apply BitVec.eq_of_toNat_eq
    simp [LVec.ofBitVec, LVec.toNat_ofNat, Nat.mod_eq_of_lt bits.isLt]

/-- The fixed-width payload of one active RV32 channel. Flags are retained
until the adapter explicitly checks its non-trapping contract. -/
structure Payload where
  order : BitVec 64
  insn : Word
  trap : BitVec 1
  halt : BitVec 1
  intr : BitVec 1
  mode : BitVec 2
  ixl : BitVec 2
  rs1Addr : BitVec 5
  rs2Addr : BitVec 5
  rs1Rdata : Word
  rs2Rdata : Word
  rdAddr : BitVec 5
  rdWdata : Word
  pcRdata : Word
  pcWdata : Word
  memAddr : Word
  memRmask : ByteMask
  memWmask : ByteMask
  memRdata : Word
  memWdata : Word
  deriving DecidableEq, Repr

/-! Data-bearing ports may contain x/z in bytes that the RVFI row leaves
unconstrained.  The ordinary `Payload` remains the fully-known compatibility
view used by the existing proof examples.  `PayloadData` is the same shared
boundary with explicit knownness for the five data fields. -/

def knownByteMask (value : LVec) : ByteMask :=
  BitVec.ofNat 4 <|
    (List.range 4).foldl (fun acc byte =>
      if (List.range 8).all fun bit =>
          (value.bits[(byte * 8 + bit)]?.getD .lx).isKnown
      then acc ||| (1 <<< byte) else acc) 0

def readWordData (sample : PortSample) (name : String) :
    Option (Word × Bool × ByteMask) := do
  let value ← sample.read name
  if h : value.width = 32 then
    some (BitVec.ofNat 32 value.toTwoState.toNat,
      value.allKnown, knownByteMask value)
  else none

structure PayloadData where
  payload : Payload
  rs1Known : Bool
  rs2Known : Bool
  rdKnown : Bool
  memRKnown : ByteMask
  memWKnown : ByteMask
  deriving DecidableEq, Repr

def readPayloadData (portPrefix : String) (sample : PortSample) : Option PayloadData := do
  let order ← readBits 64 sample (portPrefix ++ "order")
  let insn ← readBits 32 sample (portPrefix ++ "insn")
  let trap ← readBits 1 sample (portPrefix ++ "trap")
  let halt ← readBits 1 sample (portPrefix ++ "halt")
  let intr ← readBits 1 sample (portPrefix ++ "intr")
  let mode ← readBits 2 sample (portPrefix ++ "mode")
  let ixl ← readBits 2 sample (portPrefix ++ "ixl")
  let rs1Addr ← readBits 5 sample (portPrefix ++ "rs1_addr")
  let rs2Addr ← readBits 5 sample (portPrefix ++ "rs2_addr")
  let (rs1Rdata, rs1Known, _) ← readWordData sample (portPrefix ++ "rs1_rdata")
  let (rs2Rdata, rs2Known, _) ← readWordData sample (portPrefix ++ "rs2_rdata")
  let rdAddr ← readBits 5 sample (portPrefix ++ "rd_addr")
  let (rdWdata, rdKnown, _) ← readWordData sample (portPrefix ++ "rd_wdata")
  let pcRdata ← readBits 32 sample (portPrefix ++ "pc_rdata")
  let pcWdata ← readBits 32 sample (portPrefix ++ "pc_wdata")
  let memAddr ← readBits 32 sample (portPrefix ++ "mem_addr")
  let memRmask ← readBits 4 sample (portPrefix ++ "mem_rmask")
  let memWmask ← readBits 4 sample (portPrefix ++ "mem_wmask")
  let (memRdata, _, memRKnown) ← readWordData sample (portPrefix ++ "mem_rdata")
  let (memWdata, _, memWKnown) ← readWordData sample (portPrefix ++ "mem_wdata")
  return {
    payload := ⟨order, insn, trap, halt, intr, mode, ixl, rs1Addr, rs2Addr,
      rs1Rdata, rs2Rdata, rdAddr, rdWdata, pcRdata, pcWdata, memAddr,
      memRmask, memWmask, memRdata, memWdata⟩
    rs1Known := rs1Known
    rs2Known := rs2Known
    rdKnown := rdKnown
    memRKnown := memRKnown
    memWKnown := memWKnown }

/-! A state relation can carry the fixed-width port reads separately from the
    decoder.  This keeps the loaded-core proof responsible for the relation
    between its state and these reads, while the theorem below handles the
    purely syntactic port projection once for every RVFI row. -/
structure PayloadProjection (portPrefix : String) (sample : PortSample)
    (payload : Payload) : Prop where
  valid : readBits 1 sample (portPrefix ++ "valid") = some 1
  order : readBits 64 sample (portPrefix ++ "order") = some payload.order
  insn : readBits 32 sample (portPrefix ++ "insn") = some payload.insn
  trap : readBits 1 sample (portPrefix ++ "trap") = some payload.trap
  halt : readBits 1 sample (portPrefix ++ "halt") = some payload.halt
  intr : readBits 1 sample (portPrefix ++ "intr") = some payload.intr
  mode : readBits 2 sample (portPrefix ++ "mode") = some payload.mode
  ixl : readBits 2 sample (portPrefix ++ "ixl") = some payload.ixl
  rs1Addr : readBits 5 sample (portPrefix ++ "rs1_addr") = some payload.rs1Addr
  rs2Addr : readBits 5 sample (portPrefix ++ "rs2_addr") = some payload.rs2Addr
  rs1Rdata : readBits 32 sample (portPrefix ++ "rs1_rdata") = some payload.rs1Rdata
  rs2Rdata : readBits 32 sample (portPrefix ++ "rs2_rdata") = some payload.rs2Rdata
  rdAddr : readBits 5 sample (portPrefix ++ "rd_addr") = some payload.rdAddr
  rdWdata : readBits 32 sample (portPrefix ++ "rd_wdata") = some payload.rdWdata
  pcRdata : readBits 32 sample (portPrefix ++ "pc_rdata") = some payload.pcRdata
  pcWdata : readBits 32 sample (portPrefix ++ "pc_wdata") = some payload.pcWdata
  memAddr : readBits 32 sample (portPrefix ++ "mem_addr") = some payload.memAddr
  memRmask : readBits 4 sample (portPrefix ++ "mem_rmask") = some payload.memRmask
  memWmask : readBits 4 sample (portPrefix ++ "mem_wmask") = some payload.memWmask
  memRdata : readBits 32 sample (portPrefix ++ "mem_rdata") = some payload.memRdata
  memWdata : readBits 32 sample (portPrefix ++ "mem_wdata") = some payload.memWdata

/-- Read the standard fields as declared, without resizing or mask/address
conversion. `portPrefix = "rvfi_"` selects the usual signal names. -/
def readPayload (portPrefix : String) (sample : PortSample) : Option Payload := do
  let order ← readBits 64 sample (portPrefix ++ "order")
  let insn ← readBits 32 sample (portPrefix ++ "insn")
  let trap ← readBits 1 sample (portPrefix ++ "trap")
  let halt ← readBits 1 sample (portPrefix ++ "halt")
  let intr ← readBits 1 sample (portPrefix ++ "intr")
  let mode ← readBits 2 sample (portPrefix ++ "mode")
  let ixl ← readBits 2 sample (portPrefix ++ "ixl")
  let rs1Addr ← readBits 5 sample (portPrefix ++ "rs1_addr")
  let rs2Addr ← readBits 5 sample (portPrefix ++ "rs2_addr")
  let rs1Rdata ← readBits 32 sample (portPrefix ++ "rs1_rdata")
  let rs2Rdata ← readBits 32 sample (portPrefix ++ "rs2_rdata")
  let rdAddr ← readBits 5 sample (portPrefix ++ "rd_addr")
  let rdWdata ← readBits 32 sample (portPrefix ++ "rd_wdata")
  let pcRdata ← readBits 32 sample (portPrefix ++ "pc_rdata")
  let pcWdata ← readBits 32 sample (portPrefix ++ "pc_wdata")
  let memAddr ← readBits 32 sample (portPrefix ++ "mem_addr")
  let memRmask ← readBits 4 sample (portPrefix ++ "mem_rmask")
  let memWmask ← readBits 4 sample (portPrefix ++ "mem_wmask")
  let memRdata ← readBits 32 sample (portPrefix ++ "mem_rdata")
  let memWdata ← readBits 32 sample (portPrefix ++ "mem_wdata")
  return ⟨order, insn, trap, halt, intr, mode, ixl, rs1Addr, rs2Addr,
    rs1Rdata, rs2Rdata, rdAddr, rdWdata, pcRdata, pcWdata, memAddr,
    memRmask, memWmask, memRdata, memWdata⟩

theorem readPayload_of_projection {portPrefix : String} {sample : PortSample}
    {payload : Payload} (h : PayloadProjection portPrefix sample payload) :
    readPayload portPrefix sample = some payload := by
  simp [readPayload, h.order, h.insn, h.trap, h.halt, h.intr, h.mode,
    h.ixl, h.rs1Addr, h.rs2Addr, h.rs1Rdata, h.rs2Rdata, h.rdAddr,
    h.rdWdata, h.pcRdata, h.pcWdata, h.memAddr, h.memRmask, h.memWmask,
    h.memRdata, h.memWdata]

theorem readPayload_memAddr_of_some {portPrefix : String} {sample : PortSample}
    {payload : Payload} {addr : BitVec 32}
    (hp : readPayload portPrefix sample = some payload)
    (hm : readBits 32 sample (portPrefix ++ "mem_addr") = some addr) :
    payload.memAddr = addr := by
  unfold readPayload at hp
  simp [Option.bind_eq_some_iff, hm] at hp
  grind

def Payload.toObservation (p : Payload) : RvfiObservation :=
  { valid := true, order := p.order.toNat, insn := p.insn,
    pcRdata := p.pcRdata, pcWdata := p.pcWdata,
    trap := p.trap == 1, halt := p.halt == 1, intr := p.intr == 1,
    mode := p.mode, ixl := p.ixl,
    rs1Addr := p.rs1Addr.toFin, rs2Addr := p.rs2Addr.toFin,
    rs1Rdata := p.rs1Rdata, rs2Rdata := p.rs2Rdata,
    rdAddr := p.rdAddr.toFin, rdWdata := p.rdWdata,
    rdWdataValid := p.rdAddr.toFin != 0,
    memAddr := p.memAddr, memRmask := p.memRmask, memWmask := p.memWmask,
    memRdata := p.memRdata, memWdata := p.memWdata }

/-- Standard RVFI has no separate write-enable: `rd_addr = 0` denotes no
architectural register write. Flags outside this no-trap slice refuse before
the profile-aware observation guard is applied. -/
def Payload.toObservationFor?
    (profile : RvfiPlatformProfile) (p : Payload) : Option RvfiObservation :=
  if p.toObservation.wellFormedBFor profile = true then
    some p.toObservation
  else none

/-- The retained decoder uses the effective-address, non-terminal profile.
This is definitionally the old decoder and is the conservativity anchor for
existing RVFI proof consumers. -/
def Payload.toObservation? (p : Payload) : Option RvfiObservation :=
  if p.trap = 0 ∧ p.halt = 0 ∧ p.intr = 0 ∧
      p.toObservation.wellFormedB = true then
    some p.toObservation
  else none

/-- On rows whose control flags are clear, the profile-aware decoder has
    exactly the retained effective-profile result. -/
theorem Payload.toObservationFor?_effective_of_clear (p : Payload)
    (htrap : p.trap = 0) (hhalt : p.halt = 0) (hintr : p.intr = 0) :
    p.toObservationFor? rvfiEffectiveProfile = p.toObservation? := by
  have htrap' : p.toObservation.trap = false := by
    simp [Payload.toObservation, htrap]
  have hhalt' : p.toObservation.halt = false := by
    simp [Payload.toObservation, hhalt]
  have hintr' : p.toObservation.intr = false := by
    simp [Payload.toObservation, hintr]
  unfold Payload.toObservationFor? Payload.toObservation?
  rw [RvfiObservation.wellFormedBFor_effective p.toObservation hhalt' htrap' rfl]
  simp [htrap, hhalt, hintr]

theorem Payload.toObservation?_sound (p : Payload) (row : RvfiObservation)
    (h : p.toObservation? = some row) :
    p.trap = 0 ∧ p.halt = 0 ∧ p.intr = 0 ∧
    row.valid = true ∧ row.wellFormed ∧ row.order = p.order.toNat ∧
    row.rdWdataValid = (row.rdAddr != 0) ∧
    row.trap = false ∧ row.intr = false ∧ row.cause = none := by
  unfold toObservation? at h
  split at h
  · rename_i hflags
    cases h
    have hwell : p.toObservation.wellFormed := by
      exact hflags.2.2.2
    have htrap : (p.trap == 1) = false := by simp [hflags.1]
    have hintr : (p.intr == 1) = false := by simp [hflags.2.2.1]
    refine ⟨hflags.1, hflags.2.1, hflags.2.2.1, rfl, hwell,
      rfl, rfl, ?_, ?_, rfl⟩
    · simpa [Payload.toObservation] using htrap
    · simpa [Payload.toObservation] using hintr
  · cases h

/-! The data-bearing decoder exposes the same profile-aware observation as
    the ordinary payload decoder.  Knownness is additional information for
    the data checks, never a second wire interpretation. -/
def PayloadData.toObservationFor?
    (profile : RvfiPlatformProfile) (d : PayloadData) : Option RvfiObservation :=
  d.payload.toObservationFor? profile

theorem Payload.toObservationFor?_sound (profile : RvfiPlatformProfile)
    (p : Payload) (row : RvfiObservation)
    (h : p.toObservationFor? profile = some row) :
    row.valid = true ∧ row = p.toObservation ∧
      row.wellFormedBFor profile = true := by
  unfold Payload.toObservationFor? at h
  split at h
  · cases h
    exact ⟨rfl, rfl, ‹_›⟩
  · cases h

theorem Payload.toObservation?_memAddr (p : Payload) (row : RvfiObservation)
    (h : p.toObservation? = some row) : row.memAddr = p.memAddr := by
  unfold toObservation? at h
  split at h
  · have hs : Payload.toObservation p = row := Option.some.inj h
    rw [← hs]
    rfl
  · simp at h

/-- Canonical representative of an invalid cycle. Its payload is not read
from hardware and has no retirement meaning. -/
def bubble : RvfiObservation :=
  { valid := false, insn := 0, pcRdata := 0, pcWdata := 0 }

/-- Decode one sample. A failed or unknown valid bit is not a bubble. -/
def decode (portPrefix : String) (sample : PortSample) : Option RvfiObservation := do
  let valid ← readBits 1 sample (portPrefix ++ "valid")
  if valid = 0 then return bubble
  else (← readPayload portPrefix sample).toObservation?

def decodeFor (profile : RvfiPlatformProfile) (portPrefix : String)
    (sample : PortSample) : Option RvfiObservation := do
  let valid ← readBits 1 sample (portPrefix ++ "valid")
  if valid = 0 then return bubble
  else (← readPayload portPrefix sample).toObservationFor? profile

theorem decode_of_projection {portPrefix : String} {sample : PortSample}
    {payload : Payload} {row : RvfiObservation}
    (h : PayloadProjection portPrefix sample payload)
    (hrow : payload.toObservation? = some row) :
    decode portPrefix sample = some row := by
  simp [decode, h.valid, readPayload_of_projection h, hrow]

theorem decodeFor_of_projection {profile : RvfiPlatformProfile}
    {portPrefix : String} {sample : PortSample}
    {payload : Payload} {row : RvfiObservation}
    (h : PayloadProjection portPrefix sample payload)
    (hrow : payload.toObservationFor? profile = some row) :
    decodeFor profile portPrefix sample = some row := by
  simp [decodeFor, h.valid, readPayload_of_projection h, hrow]

theorem decodeFor_valid (profile : RvfiPlatformProfile) (portPrefix : String)
    (sample : PortSample) (row : RvfiObservation)
    (h : decodeFor profile portPrefix sample = some row) :
    readBits 1 sample (portPrefix ++ "valid") =
      some (BitVec.ofBool row.valid) := by
  unfold decodeFor at h
  cases hv : readBits 1 sample (portPrefix ++ "valid") with
  | none => simp [hv] at h
  | some valid =>
      rw [hv] at h
      change (if valid = 0 then some bubble else
        (readPayload portPrefix sample).bind
          (Payload.toObservationFor? profile)) = some row at h
      by_cases hz : valid = 0
      · simp [hz] at h
        subst row
        simp [hz, bubble, BitVec.ofBool]
      · rw [ite_eq_right hz] at h
        cases hp : readPayload portPrefix sample with
        | none => simp [hp] at h
        | some payload =>
            rw [hp] at h
            change payload.toObservationFor? profile = some row at h
            cases hobs : payload.toObservationFor? profile with
            | none => simp [hobs] at h
            | some observation =>
                simp [hobs] at h
                subst row
                have hvalid : observation.valid = true := by
                  unfold Payload.toObservationFor? at hobs
                  split at hobs
                  · cases hobs
                    rfl
                  · cases hobs
                have hone : valid = 1 := by
                  apply BitVec.eq_of_toNat_eq
                  have hlt := valid.isLt
                  have hne : valid.toNat ≠ 0 := by
                    intro heq
                    exact hz (BitVec.eq_of_toNat_eq heq)
                  change valid.toNat = 1
                  change valid.toNat < 2 at hlt
                  omega
                simp [hone, hvalid, BitVec.ofBool]

/-- A known-invalid cycle ignores even absent or unknown payload ports. -/
theorem decodeFor_bubble (profile : RvfiPlatformProfile) (portPrefix : String)
    (sample : PortSample)
    (h : readBits 1 sample (portPrefix ++ "valid") = some 0) :
    decodeFor profile portPrefix sample = some bubble := by
  simp [decodeFor, h]

/-- A known-invalid cycle ignores even absent or unknown payload ports. -/
theorem decode_bubble (portPrefix : String) (sample : PortSample)
    (h : readBits 1 sample (portPrefix ++ "valid") = some 0) :
    decode portPrefix sample = some bubble := by
  simp [decode, h]

/-- Successful decoding preserves the actual valid bit; it cannot turn an
unknown or malformed active row into a bubble. -/
theorem decode_valid (portPrefix : String) (sample : PortSample) (row : RvfiObservation)
    (h : decode portPrefix sample = some row) :
    readBits 1 sample (portPrefix ++ "valid") = some (BitVec.ofBool row.valid) := by
  unfold decode at h
  cases hv : readBits 1 sample (portPrefix ++ "valid") with
  | none => simp [hv] at h
  | some valid =>
      rw [hv] at h
      change (if valid = 0 then some bubble else
        (readPayload portPrefix sample).bind Payload.toObservation?) = some row at h
      by_cases hz : valid = 0
      · simp [hz] at h
        subst row
        simp [hz, bubble, BitVec.ofBool]
      · rw [ite_eq_right hz] at h
        cases hp : readPayload portPrefix sample with
        | none => simp [hp] at h
        | some payload =>
            rw [hp] at h
            change payload.toObservation? = some row at h
            have hr := (payload.toObservation?_sound row h).2.2.2.1
            have hone : valid = 1 := by
              apply BitVec.eq_of_toNat_eq
              have hlt := valid.isLt
              have hne : valid.toNat ≠ 0 := by
                intro heq
                exact hz (BitVec.eq_of_toNat_eq heq)
              change valid.toNat = 1
              change valid.toNat < 2 at hlt
              omega
            simp [hr, hone, BitVec.ofBool]

/-- The post-cycle convention for registered RVFI outputs. This reads only
the trusted post sample; the core invariant must justify that convention. -/
def decodePost (portPrefix : String) (sample : CycleObs PortSample) : Option RvfiObservation :=
  decode portPrefix sample.post

end LeanModels.Refine.RvfiPorts

#print axioms LeanModels.Refine.RvfiPorts.readBits_eq_some_iff
#print axioms LeanModels.Refine.RvfiPorts.readBits_ofBitVec
#print axioms LeanModels.Refine.RvfiPorts.Payload.toObservation?_sound
#print axioms LeanModels.Refine.RvfiPorts.decodeFor_of_projection
#print axioms LeanModels.Refine.RvfiPorts.decodeFor_valid
#print axioms LeanModels.Refine.RvfiPorts.decodeFor_bubble
#print axioms LeanModels.Refine.RvfiPorts.Payload.toObservationFor?_sound
#print axioms LeanModels.Refine.RvfiPorts.decode_valid
