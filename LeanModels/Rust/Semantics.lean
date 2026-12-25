import LeanModels.Rust.Ast

namespace LeanModels.Rust

/-! A first executable MIR family.  The relation is primary: `Step` describes
one structured MIR statement, and `Steps` composes those relation clauses.
`run` is the kernel-reducible fold used by checks and is proved to be in the
relation below.  Unsupported places, rvalues, terminators and control-flow
shapes remain explicit refusals. -/

structure Pointer where
  provenance : Nat
  address : Nat
  pointeeType : Option Nat := none
  isLocal : Bool := true
  targetFrame : Option Nat := none
  projection : List Projection := []
deriving Repr, Inhabited, BEq, DecidableEq

inductive Cell where
  | int (n : Int)
  | pointer (p : Pointer)
  | aggregate (fields : List Cell)
  | enum (variant : Nat) (fields : List Cell)
  | bytes (values : List Nat)
  | unit
deriving Repr, Inhabited, BEq

inductive Slot where
  | uninit
  | value (n : Int)
  | cell (value : Cell)
deriving Repr, Inhabited, BEq

structure State where
  locals : List (Nat × Slot) := []
  sharedLocals : List (Nat × Nat × Slot) := []
  frameId : Nat := 0
  localTypes : List (Nat × Nat) := []
  placements : List (Nat × Nat) := []
  types : List TypeLayout := []
  allocations : List Allocation := []
  /-- Semantic values written to heap allocations.  Bytes remain the canonical
  representation for scalar reads, while this side table preserves pointer and
  aggregate provenance that cannot be reconstructed from raw bytes. -/
  allocationCells : List (Nat × Nat × Cell) := []
  provenance : List (Nat × Nat) := []
deriving Repr, Inhabited, BEq

inductive Event where
  | storageLive (localId : Nat)
  | storageDead (localId : Nat)
  | assign (localId : Nat) (value : Int)
  | assignOpaque (localId : Nat)
  | placeMention (localId : Nat)
  | call (callee : String)
  | drop (localId : Nat)
deriving Repr, Inhabited, BEq

structure Trace where
  state : State
  events : List Event
deriving Repr, Inhabited, BEq

inductive Refusal where
  | unsupported (what : String)
  | malformed (what : String)
deriving Repr, Inhabited, BEq

inductive Outcome where
  | returned (trace : Trace)
  | panicked
  | ub (kind : String)
  | refused (reason : Refusal)
  | outOfFuel
deriving Repr, Inhabited, BEq

inductive CheckedOutcome where
  | value (n : Int)
  | overflow (wrapped : Int)
deriving Repr, Inhabited, BEq

def Outcome.isReturned : Outcome → Bool
  | .returned _ => true
  | _ => false

def Refusal.label : Refusal → String
  | .unsupported what => "unsupported:" ++ what
  | .malformed what => "malformed:" ++ what

def Outcome.label : Outcome → String
  | .returned _ => "returned"
  | .panicked => "panicked"
  | .ub kind => "ub:" ++ kind
  | .refused reason => "refused:" ++ reason.label
  | .outOfFuel => "out_of_fuel"

def setSlot (s : State) (localId : Nat) (slot : Slot) : State :=
  { s with locals := (localId, slot) :: s.locals.filter (fun item => item.1 != localId) }

def littleEndian (bytes : List Nat) (shift : Nat := 0) : Nat :=
  match bytes with
  | [] => 0
  | byte :: rest => byte * 256 ^ shift + littleEndian rest (shift + 1)

def bytesValue (bytes : List Nat) : Option Int :=
  if bytes.length ≤ 8 ∧ bytes.all (· ≤ 255) then
    some (Int.ofNat (littleEndian bytes))
  else none

def placementOf (s : State) (localId : Nat) : Nat :=
  (s.placements.find? (fun item => item.1 == localId)).map (·.2) |>.getD localId

def allocationPlacementsFrom (placement : Nat → Nat) (index : Nat) :
    List Allocation → List (Nat × Nat)
  | [] => []
  | _ :: rest => (index, placement index) :: allocationPlacementsFrom placement (index + 1) rest

def allocationPlacements (placement : Nat → Nat) (allocations : List Allocation) :
    List (Nat × Nat) :=
  allocationPlacementsFrom placement 0 allocations

def sameProvenance (left right : Pointer) : Prop :=
  left.provenance = right.provenance

theorem pointer_address_independent (provenance address₁ address₂ : Nat) :
    sameProvenance
      { provenance, address := address₁ }
      { provenance, address := address₂ } := by
  rfl

structure AllocationChoice where
  address : Nat
deriving Repr, Inhabited, BEq, DecidableEq

inductive ForeignSpec where
  | allocator (zeroed : Bool) (argumentCount : Nat)
  | noop
deriving Repr, Inhabited, BEq, DecidableEq

abbrev ForeignRegistry := String → Option ForeignSpec

def isNoAllocShim (callee : String) : Bool :=
  callee.endsWith "__rust_no_alloc_shim_is_unstable_v2"

def allocatorForeignSpec (callee : String) : Option ForeignSpec :=
  if isNoAllocShim callee then
    some .noop
  else if callee.contains "__rust_alloc_zeroed" then
    some (.allocator true 2)
  else if callee.contains "__rust_alloc" then
    some (.allocator false 2)
  else none

def emptyForeignRegistry : ForeignRegistry := fun _ => none

def allocatorForeignRegistry : ForeignRegistry := allocatorForeignSpec

def allocationDisjoint (base size otherBase otherSize : Nat) : Prop :=
  base + size ≤ otherBase ∨ otherBase + otherSize ≤ base

def allocationChoiceValid (s : State) (size align : Nat)
    (choice : AllocationChoice) : Prop :=
  0 < size ∧
  0 < align ∧
  choice.address % align = 0 ∧
  ∀ allocation, allocation ∈ s.allocations →
    ∀ base, allocation.address = some base →
      allocationDisjoint choice.address size base allocation.bytes.length


def allocationDisjointBool (base size otherBase otherSize : Nat) : Bool :=
  base + size ≤ otherBase || otherBase + otherSize ≤ base

def allocationChoiceValidBool (s : State) (size align : Nat)
    (choice : AllocationChoice) : Bool :=
  0 < size &&
  0 < align &&
  choice.address % align == 0 &&
  s.allocations.all (fun allocation =>
    match allocation.address with
    | none => true
    | some base => allocationDisjointBool choice.address size base allocation.bytes.length)

def allocationHighWaterMark (s : State) (index : Nat) : List Allocation → Nat
  | [] => 0
  | allocation :: rest =>
      let base := allocation.address.getD (placementOf s index)
      max (base + allocation.bytes.length) (allocationHighWaterMark s (index + 1) rest)

def alignUp (address align : Nat) : Nat :=
  if align == 0 then address else ((address + align - 1) / align) * align

def nextAllocationAddress (s : State) (align : Nat) : Nat :=
  alignUp (allocationHighWaterMark s 0 s.allocations) align

def allocatorStep (s : State) (size align : Nat) (zeroed : Bool)
    (choice : AllocationChoice) : State × Cell :=
  let provenance := s.allocations.length
  -- `__rust_alloc` leaves the bytes uninitialised: 256, the loader's out-of-range marker.
  let bytes := List.replicate size (if zeroed then 0 else 256)
  let allocation : Allocation :=
    { id := "foreign-allocation-" ++ toString provenance
      bytes := bytes
      bytesValid := zeroed
      provenance := []
      align := align
      address := some choice.address }
  let pointer : Pointer :=
    { provenance := provenance
      address := choice.address
      pointeeType := none
      isLocal := false
      targetFrame := none
      projection := [] }
  ({ s with allocations := s.allocations ++ [allocation] }, .pointer pointer)

def AllocatorStep (s s' : State) (size align : Nat) (zeroed : Bool)
    (result : Cell) : Prop :=
  ∃ choice, allocationChoiceValid s size align choice ∧
    allocatorStep s size align zeroed choice = (s', result)

def allocatorRun (s : State) (size align : Nat) (zeroed : Bool)
    (choice : AllocationChoice) (_valid : allocationChoiceValid s size align choice) :
    State × Cell :=
  allocatorStep s size align zeroed choice

theorem allocatorRun_in_step {s : State} {size align : Nat} {zeroed : Bool}
    {choice : AllocationChoice} (valid : allocationChoiceValid s size align choice) :
    AllocatorStep s (allocatorRun s size align zeroed choice valid).1 size align zeroed
      (allocatorRun s size align zeroed choice valid).2 := by
  exact ⟨choice, valid, rfl⟩

theorem allocatorStep_pointer_provenance {s : State} {size align : Nat}
    {zeroed : Bool} {choice : AllocationChoice} {s' : State} {pointer : Pointer}
    (h : allocatorStep s size align zeroed choice = (s', .pointer pointer)) :
    pointer.provenance = s.allocations.length ∧ pointer.address = choice.address := by
  have hp := congrArg Prod.snd h
  simp [allocatorStep] at hp
  cases hp
  exact ⟨rfl, rfl⟩

def slotCell : Slot → Option Cell
  | .uninit => none
  | .value value => some (.int value)
  | .cell value => some value

def cellInt : Cell → Option Int
  | .int value => some value
  | .aggregate [inner] => cellInt inner
  | _ => none

def cellSlot : Cell → Slot
  | .int value => .value value
  | value => .cell value

def shareCell (frameId : Nat) : Cell → Cell
  | .pointer pointer =>
      if pointer.isLocal then
        .pointer { pointer with isLocal := false, targetFrame := some frameId }
      else .pointer pointer
  | .aggregate fields => .aggregate (fields.map (shareCell frameId))
  | .enum variant fields => .enum variant (fields.map (shareCell frameId))
  | value => value

def normalizeAbiCell : Cell → Cell
  | .aggregate [inner] =>
      match normalizeAbiCell inner with
      | .pointer pointer => .pointer pointer
      | value => .aggregate [value]
  | .aggregate fields => .aggregate (fields.map normalizeAbiCell)
  | .enum variant fields => .enum variant (fields.map normalizeAbiCell)
  | value => value

def localSlot (s : State) (localId : Nat) : Option Slot :=
  s.locals.find? (fun item => item.1 == localId) |>.map (·.2)

def localType (s : State) (localId : Nat) : Option Nat :=
  s.localTypes.find? (fun item => item.1 == localId) |>.map (·.2)

def sharedSlot (s : State) (frameId localId : Nat) : Option Slot :=
  s.sharedLocals.find? (fun item => item.1 == frameId && item.2.1 == localId) |>.map (·.2.2)

def setSharedSlot (s : State) (frameId localId : Nat) (slot : Slot) : State :=
  { s with
    sharedLocals := (frameId, localId, slot) ::
      s.sharedLocals.filter (fun item => !(item.1 == frameId && item.2.1 == localId)) }

/-- A caller's slot as its callee sees it: pointers to the caller's own locals inside the slot
are tagged with the caller's frame, so a callee never resolves them against its own locals. -/
def shareSlot (frameId : Nat) : Slot → Slot
  | .cell value => .cell (shareCell frameId value)
  | slot => slot

def sharedSlotsFrom (frameId : Nat) : List (Nat × Slot) → List (Nat × Nat × Slot)
  | [] => []
  | (localId, slot) :: rest => (frameId, localId, shareSlot frameId slot) :: sharedSlotsFrom frameId rest

def findTypeLayout (s : State) (ty : Nat) : Option TypeLayout :=
  s.types.find? (fun item => item.id == toString ty)

def findSourceTypeLayout (s : State) (ty : Nat) : Option TypeLayout :=
  s.types.find? (fun item => item.sourceId == some ty)

/-- The integer that `bytes` encode at type `ty`.  The bytes must be exactly the type's size: a
longer list (a whole allocation read at a narrower pointee type, an 8-byte chunk cut from an
aggregate) is not the value of that type, and refuses. -/
def typedBytesValue (s : State) (ty : Nat) (bytes : List Nat) : Option Int :=
  let layout := findTypeLayout s ty
  match layout with
  | none => if s.types.isEmpty then bytesValue bytes else none
  | some info =>
    match info.sizeBits with
    | some 0 => some 0
    | some sizeBits =>
      if bytes.length * 8 = sizeBits ∧ bytes.length ≤ 8 ∧ bytes.all (· ≤ 255) then
        let raw := Int.ofNat (littleEndian bytes)
        match info.signed with
        | some true =>
            if sizeBits ≤ 64 ∧ raw ≥ 2 ^ (sizeBits - 1) then
              some (raw - 2 ^ sizeBits)
            else some raw
        | some false => some raw
        | none => none
      else none
    | none => none

def typedBytesAggregate (s : State) (ty : Nat) (bytes : List Nat) : Option Cell :=
  match (findTypeLayout s ty).orElse fun _ => findSourceTypeLayout s ty with
  | some info =>
      if info.fieldOffsets.isEmpty then none
      else if info.kind.contains "std::sync::atomic::Atomic" then
        let rec atomicFields : Nat → List Nat → List Cell
          | _, [] => []
          | index, offsetBits :: rest =>
              let offsetBytes := offsetBits / 8
              let chunk := (bytes.drop offsetBytes).take 8
              let value := match info.typeArgs.drop index |>.head? with
                | some fieldType =>
                    (typedBytesValue s fieldType chunk).map Cell.int |>.getD (Cell.bytes chunk)
                | none =>
                    (if chunk.length ≤ 8 ∧ chunk.all (· ≤ 255) then
                      some (.int (Int.ofNat (littleEndian chunk)))
                    else none).getD (Cell.bytes chunk)
              value :: atomicFields (index + 1) rest
        let fields := atomicFields 0 info.fieldOffsets
        some (.aggregate fields)
      -- Any other struct or tuple: the layout table gives field offsets but not field types, so
      -- neither a field's width nor its signedness is known (`(u8, u8)` would read 513 for its
      -- first field, `(i8, u8)` 767 for -1).  Only `std::alloc::Layout`, whose two fields are
      -- 8-byte unsigned integers (`size: usize` and the `usize`-represented `Alignment`), is
      -- decoded; every other aggregate refuses.
      else if !info.kind.contains "std::alloc::Layout" then none
      else
        let rec strictFields : Nat → List Nat → Option (List Cell)
          | _, [] => some []
          | index, offsetBits :: rest => do
              let offsetBytes := offsetBits / 8
              let chunk := (bytes.drop offsetBytes).take 8
              let value ← match info.typeArgs.drop index |>.head? with
                | some fieldType => (typedBytesValue s fieldType chunk).map Cell.int
                | none =>
                    if chunk.length ≤ 8 ∧ chunk.all (· ≤ 255) then
                      some (.int (Int.ofNat (littleEndian chunk)))
                    else none
              let tail ← strictFields (index + 1) rest
              pure (value :: tail)
        (strictFields 0 info.fieldOffsets).map Cell.aggregate
  | none => none

def typedBytesEnum (s : State) (ty : Nat) (bytes : List Nat) : Option Cell :=
  match findTypeLayout s ty with
  | some info =>
      if !info.enumDirect then none else
        match info.enumTagOffsetBits, info.enumTagBytes, info.enumVariantCount with
        | some offsetBits, some tagBytes, some variantCount =>
            let chunk := (bytes.drop (offsetBits / 8)).take tagBytes
            if chunk.length == tagBytes && chunk.all (· ≤ 255) then
              let variant := littleEndian chunk
              if variant < variantCount then
                -- The payload's type and offset are not in the layout table.  They are known only
                -- for the `Option`-shaped enum: two variants, the first without fields, one type
                -- argument, and the second variant's single field of that type right after the
                -- tag.  Any other shape (`Result<u8, i8>`, whose `Err` payload would be decoded at
                -- `u8`) refuses instead of guessing.
                let payload :=
                  match variant, info.typeArgs with
                  | 0, _ => some []
                  | _, [payloadType] =>
                      if variantCount != 2 then none else
                      let payloadBytes := bytes.drop ((offsetBits / 8) + tagBytes)
                      (typedBytesValue s payloadType payloadBytes).map (fun value => [Cell.int value])
                  | _, _ => none
                payload.map (fun fields => .enum variant fields)
              else none
            else none
        | _, _, _ => none
  | none => none

def allocationCell (s : State) (provenance : Nat) (pointeeType : Option Nat) : Option Cell :=
  match s.allocationCells.find? (fun item => item.1 == provenance && item.2.1 == 0) with
  | some item => some item.2.2
  | none =>
  match s.allocations.drop provenance |>.head? with
  | some allocation =>
      match pointeeType with
      | some ty =>
          match typedBytesEnum s ty allocation.bytes with
          | some value => some value
          | none =>
              match findTypeLayout s ty with
              | some info =>
                  if info.kind.contains "MaybeUninit" then
                    some (.bytes allocation.bytes)
                  else if allocation.bytesValid then
                    (typedBytesAggregate s ty allocation.bytes).orElse fun _ =>
                      typedBytesValue s ty allocation.bytes |>.map Cell.int
                  else none
              | none =>
                  if allocation.bytesValid then
                    (typedBytesAggregate s ty allocation.bytes).orElse fun _ =>
                      typedBytesValue s ty allocation.bytes |>.map Cell.int
                  else none
      | none => none
  | none => none

def setAllocationCell (s : State) (provenance offset : Nat) (value : Cell) : State :=
  { s with
    allocationCells := (provenance, offset, value) ::
      s.allocationCells.filter (fun item => !(item.1 == provenance && item.2.1 == offset)) }

def clearAllocationCells (s : State) (provenance : Nat) : State :=
  { s with allocationCells := s.allocationCells.filter (fun item => item.1 != provenance) }

def resolveProvenance (s : State) (raw : Nat) : Nat :=
  (s.provenance.find? (fun item => item.1 == raw)).map (·.2) |>.getD raw

def projectFields (s : State) (cell : Cell) : List Projection → Option Cell
  | [] => some cell
  | .field index _ :: rest =>
      match cell with
      | .aggregate fields =>
          fields.drop index |>.head? |>.bind (projectFields s · rest)
      | .enum _ fields =>
          fields.drop index |>.head? |>.bind (projectFields s · rest)
      | _ => none
  | .downcast variant :: rest =>
      match cell with
      | .enum actual _ => if actual == variant then projectFields s cell rest else none
      | _ => none
  | .deref :: _ | .unsupported _ :: _ => none

def directPointerTarget (s : State) (pointer : Pointer) : Option Cell :=
  if pointer.isLocal then
    ((localSlot s pointer.provenance).orElse (fun _ => sharedSlot s s.frameId pointer.provenance)).bind slotCell |>.bind
      (projectFields s · pointer.projection)
  else
    match pointer.targetFrame with
    | some frameId =>
        let target := (sharedSlot s frameId pointer.provenance).bind slotCell |>.map (shareCell frameId)
        target.bind (projectFields s · pointer.projection)
    | none => match pointer.pointeeType with
        | some ty => allocationCell s pointer.provenance (some ty) |>.bind
            (projectFields s · pointer.projection)
        | none => allocationCell s pointer.provenance none |>.bind
            (projectFields s · pointer.projection)

def pointerSlotCell (s : State) (pointer : Pointer) (slot : Slot) : Option Cell :=
  match slotCell slot, pointer.pointeeType with
  | some (.bytes bytes), some ty =>
      (typedBytesEnum s ty bytes).orElse fun _ =>
        (typedBytesAggregate s ty bytes).orElse fun _ => some (.bytes bytes)
  | value, _ => value

def pointerTarget (s : State) (pointer : Pointer) : Option Cell :=
  if pointer.isLocal then
    let target := (localSlot s pointer.provenance).orElse (fun _ => sharedSlot s s.frameId pointer.provenance)
    match pointer.projection with
    | .deref :: rest => do
        let cell ← target.bind (pointerSlotCell s pointer)
        match cell with
        | .pointer nested =>
            let value ← directPointerTarget s nested
            projectFields s value rest
        | _ => none
    | projection => target.bind (pointerSlotCell s pointer) |>.bind (projectFields s · projection)
  else
    match pointer.targetFrame with
    | some frameId =>
        let target := (sharedSlot s frameId pointer.provenance).bind (pointerSlotCell s pointer)
          |>.map (shareCell frameId)
        match pointer.projection with
        | .deref :: rest => do
            let cell ← target
            match cell with
            | .pointer nested =>
                let value ← directPointerTarget s nested
                projectFields s value rest
            | _ => none
        | projection => target.bind (projectFields s · projection)
    | none => match pointer.pointeeType with
        | some ty => allocationCell s pointer.provenance (some ty) |>.bind
            (projectFields s · pointer.projection)
        | none => allocationCell s pointer.provenance none |>.bind
            (projectFields s · pointer.projection)

/-- Strip single-field aggregate wrappers.  A separate structural function, so that
`projectCell` stays structural on its projection list: the runners must remain
kernel-reducible, or every `decide`/`rfl` check over a run gets stuck. -/
def unwrapSingleton : Cell → Cell
  | .aggregate [inner] => unwrapSingleton inner
  | value => value
termination_by structural value => value

def projectCell (s : State) (cell : Cell) : List Projection → Option Cell
  | [] => some cell
  | .deref :: rest =>
      match cell with
      | .pointer pointer =>
          (pointerTarget s pointer).bind (projectCell s · rest)
      | _ => none
  | .field index _ :: rest =>
      match cell with
      | .pointer pointer =>
          if index == 0 && pointer.projection.isEmpty then
            projectCell s cell rest
          else
            let target :=
              if pointer.isLocal then ((localSlot s pointer.provenance).orElse (fun _ => sharedSlot s s.frameId pointer.provenance)).bind slotCell
              else match pointer.targetFrame with
                | some frameId =>
                    (sharedSlot s frameId pointer.provenance).bind slotCell |>.map (shareCell frameId)
                | none => match pointer.pointeeType with
                  | some ty => allocationCell s pointer.provenance (some ty)
                  | none => allocationCell s pointer.provenance none
            target.bind (projectFields s · (.field index 0 :: rest))
      | .aggregate fields =>
          fields.drop index |>.head? |>.bind (projectCell s · rest)
      | .enum _ fields =>
          fields.drop index |>.head? |>.bind (projectCell s · rest)
      | _ => none
  | .downcast variant :: rest =>
      match cell with
      | .enum actual _ => if actual == variant then projectCell s cell rest else none
      | _ => none
  | .unsupported _ :: _ => none

def readCell (s : State) (place : Place) : Option Cell :=
  localSlot s place.localId |>.bind slotCell |>.bind fun cell =>
    match projectCell s cell place.projection with
    | some value => some value
    | none =>
        -- ABI arguments may arrive as their exact bytes even when MIR immediately
        -- projects a field. Decode the local's typed aggregate before applying the
        -- projection, preserving the layout-defined field offsets and widths.
        match cell, localType s place.localId with
        | .bytes bytes, some ty =>
            typedBytesAggregate s ty bytes |>.bind (projectCell s · place.projection)
        | _, _ => none

def updateCellProjection : Cell → List Projection → Cell → Option Cell
  | cell, [], value => some value
  | .aggregate fields, .field index _ :: rest, value => do
      let old ← fields.drop index |>.head?
      let updated ← updateCellProjection old rest value
      pure (.aggregate (fields.set index updated))
  | .enum variant fields, .field index _ :: rest, value => do
      let old ← fields.drop index |>.head?
      let updated ← updateCellProjection old rest value
      pure (.enum variant (fields.set index updated))
  | .enum variant fields, .downcast expected :: rest, value =>
      if variant == expected then updateCellProjection (.enum variant fields) rest value else none
  | _, .field _ _ :: _, _ | _, .downcast _ :: _, _ => none
  | _, .deref :: _ , _ | _, .unsupported _ :: _, _ => none

def writeSharedProjection (s : State) (frameId localId : Nat) :
    List Projection → Cell → Option State
  | [], value =>
      if (sharedSlot s frameId localId).isSome then
        some (setSharedSlot s frameId localId (cellSlot value))
      else none
  | projections, value => do
      let cell ← sharedSlot s frameId localId |>.bind slotCell
      let updated ← updateCellProjection cell projections value
      pure (setSharedSlot s frameId localId (cellSlot updated))

def natLittleEndian : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, value => value % 256 :: natLittleEndian count (value / 256)

def encodeCellBytes (s : State) (ty : Nat) : Cell → Option (List Nat)
  | .aggregate [inner] => encodeCellBytes s ty inner
  | .int value => do
      let info ← findTypeLayout s ty
      let width ← info.sizeBits
      let signed ← info.signed
      if width == 0 || width % 8 != 0 then none else
        let modulus := (2 : Int) ^ width
        let raw := value % modulus
        let normalized := if signed && raw ≥ 2 ^ (width - 1) then raw - modulus else raw
        let unsigned := if normalized < 0 then normalized + modulus else normalized
        some (natLittleEndian (width / 8) unsigned.toNat)
  | .bytes values => if values.all (· ≤ 255) then some values else none
  | .unit => some []
  | _ => none

def updateAllocationBytes (index : Nat) (bytes : List Nat) (valid : Bool) :
    List Allocation → Option (List Allocation)
  | [] => none
  | allocation :: rest =>
      match index with
      | 0 => some ({ allocation with bytes := bytes, bytesValid := valid } :: rest)
      | index + 1 => updateAllocationBytes index bytes valid rest |>.map (allocation :: ·)

def writeAllocationCell (s : State) (pointer : Pointer) (valueType : Option Nat)
    (value : Cell) : Option State := do
  if pointer.projection != [] then none else
  let allocation ← s.allocations.drop pointer.provenance |>.head?
  let base ← allocation.address
  if pointer.address < base then none else
  let offset := pointer.address - base
  let ty ← pointer.pointeeType.orElse (fun _ => valueType)
  let payload ← encodeCellBytes s ty value
  if offset + payload.length > allocation.bytes.length then none else
  let bytes := allocation.bytes.take offset ++ payload ++
    allocation.bytes.drop (offset + payload.length)
  let valid := allocation.bytesValid || (offset == 0 && payload.length == allocation.bytes.length)
  let allocations ← updateAllocationBytes pointer.provenance bytes valid s.allocations
  let state := clearAllocationCells { s with allocations := allocations } pointer.provenance
  some (setAllocationCell state pointer.provenance offset value)

/-- MIR writes preserve the semantic value even when its byte representation
cannot be decoded by this evaluator.  This is the memory-interface write case
for pointer-bearing aggregates.  Scalar writes still take the byte path above.
The whole-allocation check prevents a value from being cached outside the
allocation it denotes. -/
def writeAllocationSemanticCell (s : State) (pointer : Pointer) (valueType : Option Nat)
    (value : Cell) : Option State := do
  if pointer.projection != [] then none else
  let allocation ← s.allocations.drop pointer.provenance |>.head?
  let base ← allocation.address
  if pointer.address < base then none else
  let offset := pointer.address - base
  if offset != 0 then none else
  let ty ← pointer.pointeeType.orElse (fun _ => valueType)
  let info ← findTypeLayout s ty
  let bits ← info.sizeBits
  if bits % 8 != 0 || bits / 8 != allocation.bytes.length then none else
  some (setAllocationCell (clearAllocationCells s pointer.provenance)
    pointer.provenance offset value)

def encodeUntypedInt (width : Nat) (value : Int) : Option (List Nat) :=
  if width == 0 || width > 8 then none else
    let bits := width * 8
    let modulus := (2 : Int) ^ bits
    let raw := value % modulus
    let unsigned := if raw < 0 then raw + modulus else raw
    some (natLittleEndian width unsigned.toNat)

def flattenUntypedAggregate : Cell → Option (List Int)
  | .int value => some [value]
  | .aggregate fields => fields.mapM flattenUntypedAggregate |>.map List.flatten
  | _ => none

def writeUntypedAllocationAggregate (s : State) (pointer : Pointer) (value : Cell) : Option State := do
  if pointer.projection != [] then none else
  let allocation ← s.allocations.drop pointer.provenance |>.head?
  let base ← allocation.address
  if pointer.address < base then none else
  let offset := pointer.address - base
  let values ← flattenUntypedAggregate value
  if values.isEmpty then none else
  let available := allocation.bytes.length - offset
  if available % values.length != 0 then none else
  let width := available / values.length
  let payload ← values.mapM (encodeUntypedInt width)
  let payload := payload.flatten
  if offset + payload.length > allocation.bytes.length then none else
  let bytes := allocation.bytes.take offset ++ payload ++
    allocation.bytes.drop (offset + payload.length)
  let valid := allocation.bytesValid || (offset == 0 && payload.length == allocation.bytes.length)
  let allocations ← updateAllocationBytes pointer.provenance bytes valid s.allocations
  let state := clearAllocationCells { s with allocations := allocations } pointer.provenance
  some (setAllocationCell state pointer.provenance offset value)

def projectedFieldTypes : List Projection → Option (List Nat)
  | [] => some []
  | .field _ width :: rest => projectedFieldTypes rest |>.map (width :: ·)
  | _ :: _ => none

def fieldTypesFillAllocation (s : State) (available : Nat) : List Nat → Bool
  | [] => true
  | ty :: rest =>
      match findTypeLayout s ty with
      | some info =>
          match info.sizeBits with
          | some bits => bits % 8 == 0 && bits / 8 == available && fieldTypesFillAllocation s available rest
          | none => false
      | none => false

def writeProjectedAllocationCell (s : State) (pointer : Pointer)
    (projections : List Projection) (value : Cell) : Option State := do
  if projections == [] then none
  let fieldTypes ← projectedFieldTypes projections
  let finalType ← fieldTypes.reverse.head?
  let allocation ← s.allocations.drop pointer.provenance |>.head?
  let base ← allocation.address
  if pointer.address < base then none
  let offset := pointer.address - base
  if offset > allocation.bytes.length then none
  let available := allocation.bytes.length - offset
  if !fieldTypesFillAllocation s available fieldTypes then none
  let targetInfo ← findTypeLayout s finalType
  let targetBits ← targetInfo.sizeBits
  if targetBits % 8 != 0 || targetBits / 8 != available then none
  let target := { pointer with projection := [] }
  (writeAllocationCell s target (some finalType) value).orElse fun _ =>
    writeUntypedAllocationAggregate s target value

def writeLocalProjection (s : State) (localId : Nat) : List Projection → Cell → Option State
  | [], value => some (setSlot s localId (cellSlot value))
  | projections, value => do
      let cell ← localSlot s localId |>.bind slotCell
      let updated ← updateCellProjection cell projections value
      pure (setSlot s localId (cellSlot updated))

/-! A MIR place may dereference a pointer whose own place already carries a
projection.  Follow that chain before applying the remaining field projection.
Each terminal case delegates to the existing storage-specific writer, so byte
encoding, semantic allocation cells, and caller-frame propagation keep their
current checks. -/
def writePointerTerminal (s : State) (pointer : Pointer) (projections : List Projection)
    (valueType : Option Nat) (value : Cell) : Option State :=
  match projections with
  | [] =>
      if pointer.isLocal then
        writeLocalProjection s pointer.provenance [] value
      else
        match pointer.targetFrame with
        | some frameId => writeSharedProjection s frameId pointer.provenance [] value
        | none =>
          (writeAllocationCell s { pointer with projection := [] } valueType value).orElse fun _ =>
            (writeUntypedAllocationAggregate s { pointer with projection := [] } value).orElse fun _ =>
              writeAllocationSemanticCell s { pointer with projection := [] } valueType value
  | (.field _ _) :: _ | (.downcast _) :: _ | (.unsupported _) :: _ =>
      if pointer.isLocal then
        writeLocalProjection s pointer.provenance projections value
      else
        match pointer.targetFrame with
        | some frameId => writeSharedProjection s frameId pointer.provenance projections value
        | none => writeProjectedAllocationCell s { pointer with projection := [] } projections value
  | .deref :: _ => none

def writePointerProjection (s : State) (pointer : Pointer) (projections : List Projection)
    (valueType : Option Nat) (value : Cell) : Option State :=
  match projections with
  | [] | (.field _ _) :: _ | (.downcast _) :: _ | (.unsupported _) :: _ =>
      writePointerTerminal s pointer projections valueType value
  | .deref :: rest =>
      let base := { pointer with projection := [] }
      match directPointerTarget s base with
      | some (.pointer nested) =>
          match nested.projection with
          | [] => writePointerProjection s nested rest valueType value
          | .field _ _ :: _ =>
              writePointerTerminal s nested (nested.projection ++ rest) valueType value
          | .deref :: _ | .downcast _ :: _ | .unsupported _ :: _ => none
      | some _ => writePointerProjection s base rest valueType value
      | none => none
termination_by projections

def writeCellTyped (s : State) (place : Place) (valueType : Option Nat) (value : Cell) : Option State :=
  match place.projection with
  | [] => some (setSlot s place.localId (cellSlot value))
  | .deref :: rest =>
      localSlot s place.localId |>.bind slotCell |>.bind fun cell =>
        match cell with
        | .pointer pointer =>
            writePointerProjection s pointer (pointer.projection ++ rest) valueType value
        | _ => none
  | .field index _ :: rest => writeLocalProjection s place.localId (.field index 0 :: rest) value
  | .downcast _ :: _ | .unsupported _ :: _ => none

def writeCell (s : State) (place : Place) (value : Cell) : Option State :=
  writeCellTyped s place none value

@[simp] theorem writeCellTyped_no_projection (s : State) (localId : Nat)
    (valueType : Option Nat) (value : Cell) :
    writeCellTyped s { localId := localId, projection := [] } valueType value =
      some (setSlot s localId (cellSlot value)) := by
  rfl

/-- Width and signedness of an integer type (`Int`/`Uint` kinds of 1 to 64 bits) from the
layout table. -/
def intShape (s : State) (ty : Nat) : Option (Nat × Bool) :=
  match findTypeLayout s ty with
  | some info =>
      if !(info.kind.startsWith "RigidTy(Int(") &&
          !(info.kind.startsWith "RigidTy(Uint(") then none else
        match info.sizeBits, info.signed with
        | some width, some signed =>
            if width == 0 || width > 64 then none else some (width, signed)
        | _, _ => none
  | none => none

/-- Two's-complement wrap of `value` into a `width`-bit integer of the given signedness. -/
def wrapInt (width : Nat) (signed : Bool) (value : Int) : Int :=
  let modulus := (2 : Int) ^ width
  let raw := value % modulus
  if signed && raw ≥ 2 ^ (width - 1) then raw - modulus else raw

def castInt (s : State) (target : Nat) (value : Int) : Option Int := do
  let (width, signed) ← intShape s target
  pure (wrapInt width signed value)

def unaryIntegerNot (s : State) (ty : Nat) (value : Int) : Option Int := do
  let (width, signed) ← intShape s ty
  pure (wrapInt width signed (-value - 1))

def unaryIntegerNeg (s : State) (ty : Nat) (value : Int) : Option Int := do
  let (width, signed) ← intShape s ty
  if !signed then none else
    let wrapped := wrapInt width signed (-value)
    if wrapped == -value then some wrapped else none

def pointerMetadata (s : State) (pointer : Pointer) : Option Cell := do
  let pointee ← pointer.pointeeType
  let info ← findTypeLayout s pointee
  if info.kind.contains "Slice" || info.kind.contains "Dyn" || info.kind.contains "Str" then none
  else some (.int 0)

def pointerMetadataCell (s : State) : Cell → Option Cell
  | .pointer pointer => pointerMetadata s pointer
  | .aggregate fields => fields.drop 1 |>.head?
  | _ => none

/-- The type of a place: the local's declared type, followed through `Deref` by the layout
table's pointee.  Field and downcast projections have no recorded field type: `none`. -/
def placeType (s : State) (place : Place) : Option Nat :=
  place.projection.foldl (fun ty projection => ty.bind fun t =>
      match projection with
      | .deref => (findTypeLayout s t).bind (·.pointee)
      | _ => none) (localType s place.localId)

def operandType (s : State) : Operand → Option Nat
  | .constant _ _ ty _ _ _ => some ty
  | .copy place | .move place => placeType s place
  | .unsupported _ => none

/-- MIR's `AddWithOverflow`, `SubWithOverflow` and `MulWithOverflow` at the operands' integer
type: the wrapped result, and whether the exact result left the type's range.  An unknown
operator, or an operand type that the layout table does not give as an integer, refuses. -/
def checkedBinaryOutcome (s : State) (ty : Nat) (op : String) (left right : Int) :
    Option CheckedOutcome := do
  let (width, signed) ← intShape s ty
  let exact ← match op with
    | "Add" => some (left + right)
    | "Sub" => some (left - right)
    | "Mul" => some (left * right)
    | _ => none
  let wrapped := wrapInt width signed exact
  pure (if wrapped == exact then .value exact else .overflow wrapped)

def pointerType (s : State) (target : Nat) : Bool :=
  match findTypeLayout s target with
  | some info => info.kind.startsWith "RigidTy(RawPtr" || info.kind.startsWith "RigidTy(Ref" ||
      info.kind.startsWith "RigidTy(FnPtr"
  | none => false

def rawPointerType (s : State) (target : Nat) : Bool :=
  match findTypeLayout s target with
  | some info => info.kind.startsWith "RigidTy(RawPtr"
  | none => false

def scalarPointerRepresentationType (s : State) (target : Nat) : Bool :=
  match findTypeLayout s target with
  | some info => info.pointerRepresentation
  | none => false

/-- A transmute of an aggregate preserves its initialized machine words.  The envelope does not
record the field types of arbitrary aggregates, so this case is deliberately limited to a target
with a known aggregate representation and an equal-sized source layout.  Keeping the cells
structural preserves pointer provenance and the second word of a fat pointer without inventing a
field type or decoding an unrelated scalar. -/
def aggregateRepresentationType (s : State) (ty : Nat) : Bool :=
  match findTypeLayout s ty with
  | some info =>
      info.sizeBits.isSome &&
        (!info.fieldOffsets.isEmpty || info.kind.contains "Tuple" ||
          info.kind.contains "Adt(" || info.kind.contains "RawPtr(")
  | none => false

def transmuteAggregate (s : State) (source target : Nat) (fields : List Cell) : Option Cell := do
  let sourceInfo ← findTypeLayout s source
  let targetInfo ← findTypeLayout s target
  if sourceInfo.sizeBits == targetInfo.sizeBits && aggregateRepresentationType s target then
    pure (.aggregate fields)
  else none

/-- A pointer cast to the pointer type `target`: a dereference reads at `target`'s pointee.  A
pointer into envelope or allocator bytes takes the new pointee type (the bytes are decoded at it);
a pointer to a local or to a caller's local keeps its pointee type, because those targets are typed
cells that cannot be reinterpreted at another type, so a cast that changes the pointee refuses. -/
def retypePointer (s : State) (pointer : Pointer) (target : Nat) : Option Cell :=
  let pointee := (findTypeLayout s target).bind (·.pointee)
  if pointee == pointer.pointeeType then some (.pointer pointer)
  else if !pointer.isLocal && pointer.targetFrame.isNone then
    some (.pointer { pointer with pointeeType := pointee })
  else none

def ptrCastAggregate (s : State) (source target : Nat) (fields : List Cell) : Option Cell := do
  let sourceInfo ← findTypeLayout s source
  let targetInfo ← findTypeLayout s target
  match fields with
  | .pointer pointer :: rest =>
      let retyped ← retypePointer s pointer target
      match retyped with
      | .pointer pointer =>
          if sourceInfo.sizeBits == targetInfo.sizeBits && aggregateRepresentationType s target then
            pure (.aggregate (.pointer pointer :: rest))
          else if targetInfo.sizeBits == some 64 then
            pure (.pointer pointer)
          else none
      | _ => none
  | _ => none

def referencePointeeType (s : State) (localId : Nat) : Option Nat :=
  match localType s localId with
  | none => none
  | some ty =>
      match findTypeLayout s ty with
      | some info => info.pointee.orElse (fun _ => some ty)
      | none => some ty

def operandCell (s : State) : Operand → Option Cell
  | .constant _ bytes ty provenance zeroSized bytesValid =>
      if zeroSized then some (.int 0) else
      match findTypeLayout s ty, provenance with
      | some info, some target =>
          if info.kind.startsWith "RigidTy(RawPtr" || info.kind.startsWith "RigidTy(Ref" ||
              info.kind.startsWith "RigidTy(FnPtr" then
            let resolved := resolveProvenance s target
            some (.pointer { provenance := resolved, address := placementOf s resolved, pointeeType := info.pointee, isLocal := false })
          else if bytesValid then
            match typedBytesValue s ty bytes with
              | some value => some (.int value)
              | none => if bytes.all (· ≤ 255) then some (.bytes bytes) else none
          else some (.bytes bytes)
      | _, _ =>
          if bytesValid then
            match typedBytesValue s ty bytes with
              | some value => some (.int value)
              | none => if bytes.all (· ≤ 255) then some (.bytes bytes) else none
          else some (.bytes bytes)
  | .copy place | .move place =>
      readCell s place
  | .unsupported _ => none

def operandLocalId : Operand → Nat
  | .copy place | .move place => place.localId
  | .constant _ _ _ _ _ _ | .unsupported _ => 0

def operandValue (s : State) (operand : Operand) : Option Int :=
  operandCell s operand |>.bind cellInt

def allocatorArguments (s : State) (args : List Operand) : Option (Nat × Nat) := do
  match args with
  | [sizeOperand, alignOperand] =>
      let size ← operandValue s sizeOperand
      let align ← operandValue s alignOperand
      pure (size.toNat, align.toNat)
  | _ => none

def foreignAllocatorStep (s : State) (spec : ForeignSpec) (args : List Operand)
    (choice : AllocationChoice) : Option (State × Cell) :=
  match spec with
  | .allocator zeroed argumentCount =>
      if args.length != argumentCount then none
      else do
        let (size, align) ← allocatorArguments s args
        pure (allocatorStep s size align zeroed choice)
  | .noop => none

def foreignAllocatorRun (registry : ForeignRegistry) (s : State) (callee : String)
    (args : List Operand) (choice : AllocationChoice) : Option (State × Cell) :=
  match registry callee with
  | some spec => foreignAllocatorStep s spec args choice
  | none => none

def rvalueCell (s : State) : Rvalue → Option Cell
  | .use operand => operandCell s operand
  | .binaryEq left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      pure (.int (if leftValue == rightValue then 1 else 0))
  | .binaryNe left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      pure (.int (if leftValue != rightValue then 1 else 0))
  | .binaryLe left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      pure (.int (if leftValue ≤ rightValue then 1 else 0))
  | .binaryLt left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      pure (.int (if leftValue < rightValue then 1 else 0))
  -- Bitwise operators on the natural-number bits of nonnegative operands.  A negative
  -- operand needs its type's two's-complement width, which is not modelled here: refuse.
  | .binaryBitAnd left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      if leftValue < 0 ∨ rightValue < 0 then none
      else pure (.int (Int.ofNat (leftValue.toNat &&& rightValue.toNat)))
  | .binaryBitXor left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      if leftValue < 0 ∨ rightValue < 0 then none
      else pure (.int (Int.ofNat (leftValue.toNat ^^^ rightValue.toNat)))
  -- Rust's integer `/` rounds toward zero and `%` takes the dividend's sign: `Int.tdiv` and
  -- `Int.tmod`, not Lean's Euclidean `/` and `%` (which give -4 and 1 for -7 and 2).
  | .binaryDiv left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      if rightValue == 0 then none else pure (.int (leftValue.tdiv rightValue))
  | .binaryRem left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      if rightValue == 0 then none else pure (.int (leftValue.tmod rightValue))
  | .cast .intToInt operand target => do
      let value ← operandValue s operand
      let casted ← castInt s target value
      pure (.int casted)
  | .cast .ptrToPtr operand target => do
      if !pointerType s target then none else
        match ← operandCell s operand with
        | .pointer pointer => retypePointer s pointer target
        | .aggregate fields =>
            let source ← operandType s operand
            ptrCastAggregate s source target fields
        | _ => none
  -- A transmute keeps its bits, which the cells represent exactly only here: an integer into
  -- an integer type (the same-size bits reinterpreted at the target's signedness), an integer
  -- into a raw-pointer type (an address without provenance; a dereference refuses), and a
  -- pointer into a pointer type.  Targets with validity rules or another representation
  -- (bool, char, enums, references from integers, floats, aggregates) refuse.
  | .cast .transmute operand target => do
      match ← operandCell s operand with
      | .int value =>
          if rawPointerType s target then pure (.int value)
          else (castInt s target value).map Cell.int
      | .pointer pointer =>
          if pointerType s target || scalarPointerRepresentationType s target then
            retypePointer s pointer target
          else
            -- A pointer-to-integer transmute preserves the address bits while discarding
            -- provenance.  The target integer's width and signedness determine the result.
            (castInt s target (Int.ofNat pointer.address)).map Cell.int
      | .aggregate fields =>
          let source ← operandType s operand
          transmuteAggregate s source target fields
      | _ => none
  -- `MutToConstPointer` only retypes; `Unsize` keeps the data pointer (the slice length or
  -- vtable it adds is not represented, and reading it refuses).  Function-pointer and
  -- array-to-pointer coercions are not represented: refuse.
  | .cast (.pointerCoercion kind) operand _target =>
      if kind == "MutToConstPointer" || kind == "Unsize" then operandCell s operand else none
  -- An integer cast to a raw pointer is the address without provenance: the exposed-provenance
  -- choice is not modelled, so every dereference of the result refuses.
  | .cast .pointerWithExposedProvenance operand target => do
      if !rawPointerType s target then none else
        match ← operandCell s operand with
        | .int value => pure (.int value)
        | _ => none
  | .unary .not operand => do
      let ty ← operandType s operand
      let value ← operandValue s operand
      let info ← findTypeLayout s ty
      if info.kind.startsWith "RigidTy(Bool)" then
        if value == 0 then pure (.int 1)
        else if value == 1 then pure (.int 0)
        else none
      else (unaryIntegerNot s ty value).map Cell.int
  | .unary .neg operand => do
      let ty ← operandType s operand
      let value ← operandValue s operand
      (unaryIntegerNeg s ty value).map Cell.int
  | .unary .ptrMetadata operand => do
      pointerMetadataCell s (← operandCell s operand)
  | .cast .boxDerefTransmute operand target => do
      match ← operandCell s operand with
      | .pointer pointer =>
          let retyped ← retypePointer s pointer target
          match retyped with
          | .pointer retypedPointer =>
              -- The cast changes the pointee type of the owning pointer.  It does not
              -- dereference the allocation, so an uninitialised or opaque allocation
              -- remains a valid cast result and is checked only if a later MIR place
              -- actually reads through the pointer.
              pure (.pointer retypedPointer)
          | _ => none
      | _ => none
  | .cast _ _ _ => none
  | .checkedBinary op left right => do
      let leftValue ← operandValue s left
      let rightValue ← operandValue s right
      let ty ← operandType s left
      match ← checkedBinaryOutcome s ty op leftValue rightValue with
      | .value value => pure (.aggregate [.int value, .int 0])
      | .overflow wrapped => pure (.aggregate [.int wrapped, .int 1])
  | .ref place =>
      match place.projection with
      | [] => some (.pointer { provenance := place.localId, address := placementOf s place.localId, pointeeType := referencePointeeType s place.localId, isLocal := true })
      | .deref :: rest =>
          match localSlot s place.localId |>.bind slotCell with
          | some (.pointer pointer) =>
              some (.pointer { pointer with projection := pointer.projection ++ rest })
          | _ => none
      | projection =>
          some (.pointer { provenance := place.localId, address := placementOf s place.localId, pointeeType := referencePointeeType s place.localId, isLocal := true, projection := projection })
  | .addressOf _ place =>
      match place.projection with
      | [] =>
          some (.pointer { provenance := place.localId, address := placementOf s place.localId, pointeeType := referencePointeeType s place.localId, isLocal := true })
      | .deref :: rest =>
          match localSlot s place.localId |>.bind slotCell with
          | some (.pointer pointer) =>
              some (.pointer { pointer with projection := pointer.projection ++ rest })
          | _ => none
      | projection =>
          some (.pointer { provenance := place.localId, address := placementOf s place.localId, pointeeType := referencePointeeType s place.localId, isLocal := true, projection := projection })
  | .aggregate _ fields => do
      let values ← fields.mapM (operandCell s)
      pure (.aggregate values)
  | .adtAggregate variant fields => do
      let values ← fields.mapM (operandCell s)
      pure (.enum variant values)
  | .repeat operand count => do
      let value ← operandCell s operand
      pure (.aggregate (List.replicate count value))
  | .zstAggregate => some (.enum 0 [])
  | .discriminant place =>
      match readCell s place with
      | some (.enum variant _) => some (.int variant)
      | some (.aggregate [inner]) =>
          match inner with
          | .enum variant _ => some (.int variant)
          | _ => none
      | _ => none
  | .unsupported _ => none

def rvalueValue (s : State) (value : Rvalue) : Option Int :=
  (rvalueCell s value).bind cellInt

def eventForCell (localId : Nat) : Cell → Event
  | .int value => .assign localId value
  | _ => .assignOpaque localId

def statementStep (s : State) (statement : Statement) : Option (State × Event) :=
  match statement with
  | .storageLive localId => some (setSlot s localId .uninit, .storageLive localId)
  | .storageDead localId => some (setSlot s localId .uninit, .storageDead localId)
  | .placeMention place =>
      if readCell s place |>.isSome then some (s, .placeMention place.localId) else none
  | .assign place (.use operand) =>
      match rvalueCell s (.use operand) with
      | some cell =>
          writeCellTyped s place (operandType s operand) cell |>.map
            fun state => (state, eventForCell place.localId cell)
      | none => none
  | .assign place value =>
      match rvalueCell s value with
      | some cell => writeCell s place cell |>.map fun state => (state, eventForCell place.localId cell)
      | none => none
  | .unsupported _ => none

inductive TermResult where
  | ret
  | jump (target : Nat)
  | drop (place : Place) (target cleanup : Nat)
deriving Repr, Inhabited, BEq, DecidableEq, Lean.ToExpr

def terminatorStep (s : State) : Terminator → Option TermResult
  | .ret => some .ret
  | .goto target => some (.jump target)
  | .switchInt discr branches otherwise => do
      let value ← operandValue s discr
      some (.jump ((branches.find? (fun branch => branch.1 == value)).map (·.2) |>.getD otherwise))
  | .assert cond expected target _cleanup => do
      let value ← operandValue s cond
      if value == (if expected then 1 else 0) then some (.jump target) else none
  | .drop place target cleanup =>
      if place.projection.isEmpty then some (.drop place target cleanup) else none
  | .call _ _ _ _ _ | .resume | .unreachable | .unsupported _ => none

def dropState (s : State) (place : Place) : Option (State × Event) :=
  if place.projection.isEmpty then
    some (setSlot s place.localId .uninit, .drop place.localId)
  else none

def blockAt : List Block → Nat → Option Block
  | [], _ => none
  | block :: _, 0 => some block
  | _ :: rest, index + 1 => blockAt rest index

def Step (s : State) (statement : Statement) (s' : State) (event : Event) : Prop :=
  statementStep s statement = some (s', event)

def statementsRun : List Statement → State → Option Trace
  | [], state => some { state, events := [] }
  | statement :: rest, state => do
      let (state', event) ← statementStep state statement
      let trace ← statementsRun rest state'
      pure { trace with events := event :: trace.events }

def CfgInSteps : Nat → Body → Nat → State → Trace → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, body, blockId, state, trace =>
      ∃ block first transition,
        blockAt body.blocks blockId = some block ∧
        statementsRun block.statements state = some first ∧
        terminatorStep first.state block.terminator = some transition ∧
        (match transition with
        | .ret => trace = first
        | .jump next => ∃ suffix, CfgInSteps fuel body next first.state suffix ∧
            trace = { state := suffix.state, events := first.events ++ suffix.events }
        | .drop place target cleanup => ∃ dropState' event suffix,
            dropState first.state place = some (dropState', event) ∧
            CfgInSteps fuel body target dropState' suffix ∧
            trace = { state := suffix.state, events := first.events ++ event :: suffix.events })

inductive CfgSteps (body : Body) : Nat → State → Trace → Prop
  | ret {blockId : Nat} {state : State} {block : Block} {first : Trace}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some .ret) :
      CfgSteps body blockId state first
  | jump {blockId next : Nat} {state : State} {block : Block} {first suffix : Trace}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some (.jump next))
      (rest : CfgSteps body next first.state suffix) :
      CfgSteps body blockId state { state := suffix.state, events := first.events ++ suffix.events }
  | drop {blockId target cleanup : Nat} {state : State} {block : Block} {first suffix : Trace}
      {place : Place} {dropState' : State} {event : Event}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some (.drop place target cleanup))
      (hd : dropState first.state place = some (dropState', event))
      (rest : CfgSteps body target dropState' suffix) :
      CfgSteps body blockId state { state := suffix.state, events := first.events ++ event :: suffix.events }

def cfgRun : Nat → Body → Nat → State → Option Trace
  | 0, _, _, _ => none
  | fuel + 1, body, blockId, state => do
      let block ← blockAt body.blocks blockId
      let firstTrace ← statementsRun block.statements state
      let transition ← terminatorStep firstTrace.state block.terminator
      match transition with
      | .ret => pure firstTrace
      | .jump next =>
          let suffix ← cfgRun fuel body next firstTrace.state
          pure { state := suffix.state, events := firstTrace.events ++ suffix.events }
      | .drop place target cleanup => do
          let (dropState', event) ← dropState firstTrace.state place
          let suffix ← cfgRun fuel body target dropState'
          pure { state := suffix.state, events := firstTrace.events ++ event :: suffix.events }

def statementFailure : State → List Statement → Outcome
  | _, [] => .refused (.unsupported "statement execution")
  | state, statement :: rest =>
      match statementStep state statement with
      | some (state', _) => statementFailure state' rest
      | none =>
          match statement with
          | .assign _ (.binaryDiv _ right) | .assign _ (.binaryRem _ right) =>
              -- MIR's `Div`/`Rem` by zero is undefined behaviour; the panic is the job of the
              -- `Assert` rustc places before it.
              if operandValue state right == some 0 then .ub "division by zero"
              else .refused (.unsupported "binary arithmetic")
          | .assign _ (.checkedBinary op left right) =>
              .refused (.unsupported ("checked arithmetic operator, operands or integer type left=" ++
                  toString (repr (operandCell state left)) ++ " right=" ++
                  toString (repr (operandCell state right)) ++ " op=" ++
                  toString (repr op)))
          | .assign place (.ref target) =>
              .refused (.unsupported ("reference write place=" ++ toString (repr place) ++
                " target=" ++ toString (repr target)))
          | .assign _ (.addressOf _ _) => .refused (.unsupported "address-of write")
          | .assign _ (.aggregate _ _) => .refused (.unsupported "aggregate write")
          | .assign _ (.repeat _ _) => .refused (.unsupported "repeat write")
          | .assign _ (.cast kind operand target) =>
              .refused (.unsupported ("cast write kind=" ++ toString (repr kind) ++
                " operand=" ++ toString (repr (operandCell state operand)) ++
                " target=" ++ toString target))
          | .assign place (.use operand) =>
              match rvalueCell state (.use operand) with
              | none => .refused (.unsupported ("use operand cell=" ++
                  toString (repr (operandCell state operand)) ++
                  " operand=" ++ toString (repr operand) ++
                  " slot=" ++ toString (repr (localSlot state (operandLocalId operand))) ++
                  " target=" ++ toString (repr ((localSlot state (operandLocalId operand)).bind fun slot =>
                    (slotCell slot).bind fun cell => match cell with
                    | .pointer pointer => pointerTarget state pointer
                    | _ => none))))
              | some cell =>
                  if (writeCellTyped state place (operandType state operand) cell).isNone then
                    .refused (.unsupported "use destination local")
                  else .refused (.unsupported "use assignment")
          | .assign _ (.binaryNe _ _) => .refused (.unsupported "inequality assignment")
          | .assign _ (.binaryLe _ _) => .refused (.unsupported "less-equal assignment")
          | .assign _ (.binaryLt _ _) => .refused (.unsupported "less-than assignment")
          | .assign _ (.binaryEq left right) =>
              .refused (.unsupported ("equality assignment left=" ++
                toString (repr (operandCell state left)) ++ " right=" ++
                toString (repr (operandCell state right))))
          | .assign place (.binaryBitAnd left right) =>
              .refused (.unsupported ("bitwise assignment place=" ++ toString place.localId ++
                " left=" ++ toString (repr (operandCell state left)) ++
                " right=" ++ toString (repr (operandCell state right))))
          | .assign place (.binaryBitXor left right) =>
              .refused (.unsupported ("bitwise-xor assignment place=" ++ toString place.localId ++
                " left=" ++ toString (repr (operandCell state left)) ++
                " right=" ++ toString (repr (operandCell state right))))
          | .assign _ (.zstAggregate) => .refused (.unsupported "zst aggregate assignment")
          | .assign _ (.adtAggregate _ _) => .refused (.unsupported "adt aggregate assignment")
          | .assign place (.discriminant target) =>
              .refused (.unsupported ("discriminant assignment place=" ++
                toString (repr place) ++ " cell=" ++
                toString (repr (readCell state target)) ++ " target=" ++
                toString (repr target) ++ " slot=" ++
                toString (repr (localSlot state target.localId))))
          | .assign _ (.unary _ _) => .refused (.unsupported "assignment UnaryOp")
          | .assign _ (.unsupported kind) => .refused (.unsupported ("assignment " ++ kind))
          | .placeMention _ => .refused (.unsupported "place mention")
          | .storageLive _ | .storageDead _ | .unsupported _ =>
              .refused (.unsupported "statement")

def statementFailureAt (bodyId : String) (blockId : Nat) (state : State)
    (statements : List Statement) : Outcome :=
  match statementFailure state statements with
  | .refused (.unsupported what) =>
      .refused (.unsupported (what ++ " at " ++ bodyId ++ ":b" ++ toString blockId))
  | outcome => outcome

def cfgRunOutcome : Nat → Body → Nat → State → Outcome
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, body, blockId, state =>
      match blockAt body.blocks blockId with
      | none => .refused (.malformed "missing block")
      | some block =>
          match statementsRun block.statements state with
          | none => statementFailureAt body.instanceId blockId state block.statements
          | some firstTrace =>
              match block.terminator with
              | .ret => .returned firstTrace
              | .goto target => cfgRunOutcome fuel body target firstTrace.state
              | .switchInt discr branches otherwise =>
                  match terminatorStep firstTrace.state block.terminator with
                  | some (.jump target) => cfgRunOutcome fuel body target firstTrace.state
                  | _ => .refused (.unsupported "switch operand")
              | .assert cond expected target cleanup =>
                  match operandValue firstTrace.state cond with
                  | none => .refused (.unsupported "assert condition")
                  | some value =>
                      if value == (if expected then 1 else 0) then
                        cfgRunOutcome fuel body target firstTrace.state
                      else match cleanup with
                        | some cleanupTarget => cfgRunOutcome fuel body cleanupTarget firstTrace.state
                        | none => .panicked
              | .drop place target cleanup =>
                  match dropState firstTrace.state place with
                  | none => .refused (.unsupported "drop projection")
                  | some (dropState', _) => cfgRunOutcome fuel body target dropState'
              | .resume => .panicked
              | .unreachable => .ub "unreachable"
              | .call _ _ _ _ _ | .unsupported _ => .refused (.unsupported "terminator")

def lookupCallBody (program : Envelope) (caller : Body) (block : Nat) : Option (CallEdge × Body) := do
  let edge ← program.calls.find? (fun edge => edge.caller == caller.instanceId ∧ edge.block == block)
  let calleeId ← edge.callee
  let callee ← (program.bodies.find? (fun body => body.instanceId == calleeId)).orElse fun _ =>
    if calleeId.contains "atomic_load" || calleeId.contains "__rust_alloc" ||
        isNoAllocShim calleeId then
      some { instanceId := calleeId, blocks := [] }
    else none
  pure (edge, callee)

def callMissingBodyReason (program : Envelope) (caller : Body) (block : Nat)
    (defaultReason : String) : String :=
  match program.calls.find? (fun edge => edge.caller == caller.instanceId ∧ edge.block == block) with
  | none => defaultReason
  | some edge =>
      match edge.callee with
      | none => defaultReason ++ " without callee"
      | some calleeId =>
          if calleeId.contains "__rust_alloc" || isNoAllocShim calleeId then
            "allocator foreign registry unavailable: " ++ calleeId
          else "call target has no MIR body: " ++ calleeId

def atomicLoadCell (s : State) (operand : Operand) : Option Cell :=
  operandCell s operand |>.bind fun cell =>
    match cell with
    | .pointer pointer => pointerTarget s pointer
    | _ => none

def bodyRun (body : Body) : Option Trace :=
  cfgRun 4096 body 0 {}

def bindCallArgs : State → List Operand → Nat → Option State
  | state, [], _ => some state
  | state, operand :: rest, localId => do
      let value ← operandValue state operand
      bindCallArgs (setSlot state localId (.value value)) rest (localId + 1)

def bindCallCells : State → List Operand → Nat → Option State
  | state, [], _ => some state
  | state, operand :: rest, localId => do
      let value ← operandCell state operand
      bindCallCells (setSlot state localId (cellSlot value)) rest (localId + 1)

def bindEvaluatedCells : State → List Cell → Nat → State
  | state, [], _ => state
  | state, value :: rest, localId =>
      bindEvaluatedCells (setSlot state localId (cellSlot value)) rest (localId + 1)

def freshLocalSlots : List LocalInfo → List (Nat × Slot)
  | [] => []
  | localInfo :: rest => (localInfo.localId, .uninit) :: freshLocalSlots rest

def spreadLastTuple (values : List Cell) (expected : Nat) : Option (List Cell) :=
  match values.reverse with
  | last :: reversedPrefix =>
      match last with
      | .aggregate fields =>
          let leading := reversedPrefix.reverse
          if leading.length + fields.length == expected then some (leading ++ fields) else none
      | _ => none
  | [] => none

def callArgumentCells (state : State) (args : List Operand) (expected : Nat) : Option (List Cell) := do
  let values ← args.mapM (operandCell state)
  if values.length == expected then
    some values
  else
    spreadLastTuple values expected

def bindCallCellsFresh (caller callee : State) (expectedArgs : Nat)
    (args : List Operand) (localId : Nat) : Option State := do
  let values ← callArgumentCells caller args expectedArgs
  let frameState := { callee with frameId := caller.frameId + 1 }
  let sharedState := { frameState with
    localTypes := callee.localTypes,
    sharedLocals := sharedSlotsFrom caller.frameId caller.locals ++ caller.sharedLocals }
  pure (bindEvaluatedCells
    sharedState
    (values.map (fun value => normalizeAbiCell (shareCell caller.frameId value))) localId)

def returnValue (trace : Trace) : Option Int :=
  (trace.state.locals.find? (fun item => item.1 == 0)).bind fun item =>
    match item.2 with
    | .value value => some value
    | .cell (.int value) => some value
    | .cell _ => none
    | .uninit => none

def returnCell (trace : Trace) : Option Cell :=
  (trace.state.locals.find? (fun item => item.1 == 0)).bind fun item => slotCell item.2

def unshareCell (frameId : Nat) : Cell → Cell
  | .pointer pointer =>
      if !pointer.isLocal && pointer.targetFrame == some frameId then
        .pointer { pointer with isLocal := true, targetFrame := none }
      else .pointer pointer
  | .aggregate fields => .aggregate (fields.map (unshareCell frameId))
  | .enum variant fields => .enum variant (fields.map (unshareCell frameId))
  | value => value

def unshareSlot (frameId : Nat) : Slot → Slot
  | .cell value => .cell (unshareCell frameId value)
  | slot => slot

def inheritSharedLocals (caller : State) (callee : State) : List (Nat × Slot) :=
  callee.sharedLocals.foldl (fun locals item =>
    if item.1 == caller.frameId then
      (item.2.1, unshareSlot caller.frameId item.2.2) ::
        locals.filter (fun existing => existing.1 != item.2.1)
    else locals) caller.locals

def inheritAncestorSharedLocals (caller : State) (callee : State) : List (Nat × Nat × Slot) :=
  callee.sharedLocals.foldl (fun shared item =>
    if item.1 == caller.frameId then shared
    else
      (item.1, item.2.1, unshareSlot caller.frameId item.2.2) ::
        shared.filter (fun existing => !(existing.1 == item.1 && existing.2.1 == item.2.1)))
    caller.sharedLocals

def inheritCalleeMemory (caller callee : State) : State :=
  { caller with
    locals := inheritSharedLocals caller callee
    sharedLocals := inheritAncestorSharedLocals caller callee
    allocations := callee.allocations
    allocationCells := callee.allocationCells }

def cfgRunProgram : Nat → Envelope → Body → Nat → State → Option Trace
  | 0, _, _, _, _ => none
  | fuel + 1, program, body, blockId, state => do
      let block ← blockAt body.blocks blockId
      let firstTrace ← statementsRun block.statements state
      match block.terminator with
      | .call _ args destination (some target) _cleanup => do
          let (edge, callee) ← lookupCallBody program body blockId
          let calleeState ← bindCallArgs
            { placements := firstTrace.state.placements, types := firstTrace.state.types,
              allocations := firstTrace.state.allocations,
              allocationCells := firstTrace.state.allocationCells } args 1
          let calleeTrace ← cfgRun fuel callee 0 calleeState
          let value ← returnValue calleeTrace
          let suffix ← cfgRunProgram fuel program body target
            (setSlot (inheritCalleeMemory firstTrace.state calleeTrace.state)
              destination.localId (.value value))
          let calleeId ← edge.callee
          let events := firstTrace.events ++ (Event.call calleeId :: calleeTrace.events)
          pure { state := suffix.state, events := events ++ suffix.events }
      | .call _ _ _ none _cleanup => none
      | terminator => do
          let transition ← terminatorStep firstTrace.state terminator
          match transition with
          | .ret => pure firstTrace
          | .jump next =>
              let suffix ← cfgRunProgram fuel program body next firstTrace.state
              pure { state := suffix.state, events := firstTrace.events ++ suffix.events }
          | .drop place target cleanup => do
              let (dropState', event) ← dropState firstTrace.state place
              let suffix ← cfgRunProgram fuel program body target dropState'
              pure { state := suffix.state, events := firstTrace.events ++ event :: suffix.events }

def cfgRunProgramOutcomeWithRegistry : Nat → Envelope → ForeignRegistry → Body → Nat → State → Outcome
  | 0, _, _, _, _, _ => .outOfFuel
  | fuel + 1, program, registry, body, blockId, state =>
      match blockAt body.blocks blockId with
      | none => .refused (.malformed "missing block")
      | some block =>
          match statementsRun block.statements state with
          | none => statementFailureAt body.instanceId blockId state block.statements
          | some firstTrace =>
              match block.terminator with
              | .call _ args destination (some target) cleanup =>
                  match lookupCallBody program body blockId with
                  | none => .refused (.unsupported
                      (callMissingBodyReason program body blockId "unresolved call"))
                  | some (edge, callee) =>
                      match edge.callee with
                      | none => .refused (.unsupported "call without callee")
                      | some calleeId =>
                          if callee.blocks.isEmpty && calleeId.contains "atomic_load" then
                            match args with
                            | [operand] =>
                                match atomicLoadCell firstTrace.state operand with
                                | some value =>
                                    match writeCell firstTrace.state destination value with
                                    | some callerState =>
                                        cfgRunProgramOutcomeWithRegistry fuel program registry body target callerState
                                    | none => .refused (.unsupported "atomic load destination")
                                | none => .refused (.unsupported ("atomic load target=" ++ toString (repr (operandCell firstTrace.state operand))))
                            | _ => .refused (.unsupported "atomic load arguments")
                          else
                          -- A registry entry is only a model for a call whose MIR body is
                          -- absent (the lookup above supplies an empty synthetic body for
                          -- known foreign symbols).  Defined bodies must execute through
                          -- the ordinary call path even when their symbol name contains a
                          -- foreign-runtime marker such as `__rust_no_alloc_shim`.
                          match if callee.blocks.isEmpty then registry calleeId else none with
                          | some .noop =>
                              match writeCell firstTrace.state destination .unit with
                              | some callerState =>
                                  cfgRunProgramOutcomeWithRegistry fuel program registry body target callerState
                              | none => .refused (.unsupported ("foreign no-op destination for " ++ calleeId))
                          | some (.allocator zeroed argumentCount) =>
                              if argumentCount != 2 then
                                .refused (.unsupported ("allocator argument count for " ++ calleeId))
                              else
                                match allocatorArguments firstTrace.state args with
                                | none => .refused (.unsupported ("allocator arguments for " ++ calleeId))
                                | some (size, align) =>
                                    let choice : AllocationChoice :=
                                      { address := nextAllocationAddress firstTrace.state align }
                                    if allocationChoiceValidBool firstTrace.state size align choice then
                                      let (foreignState, value) :=
                                        allocatorStep firstTrace.state size align zeroed choice
                                      match writeCell foreignState destination value with
                                      | none => .refused (.unsupported ("allocator destination for " ++ calleeId))
                                      | some callerState =>
                                          cfgRunProgramOutcomeWithRegistry fuel program registry body target callerState
                                    else
                                      .refused (.unsupported ("allocator choice for " ++ calleeId))
                          | none =>
                          let callState : State :=
                            { locals := freshLocalSlots callee.locals,
                              placements := firstTrace.state.placements,
                              frameId := firstTrace.state.frameId,
                              sharedLocals := firstTrace.state.sharedLocals,
                              types := firstTrace.state.types,
                              allocations := firstTrace.state.allocations,
                              allocationCells := firstTrace.state.allocationCells,
                              provenance := firstTrace.state.provenance,
                              localTypes := callee.locals.map (fun loc => (loc.localId, loc.ty)) }
                           match bindCallCellsFresh firstTrace.state callState callee.argCount args 1 with
                          | none => .refused (.unsupported ("call arguments for " ++ calleeId))
                          | some calleeState =>
                              match cfgRunProgramOutcomeWithRegistry fuel program registry callee 0 calleeState with
                              | .returned calleeTrace =>
                                  match returnCell calleeTrace with
                                  | none => .refused (.unsupported "callee return value")
                                  | some value =>
                                      match writeCell (inheritCalleeMemory firstTrace.state calleeTrace.state)
                                          destination value with
                                      | none => .refused (.unsupported "call destination")
                                      | some callerState =>
                                          match cfgRunProgramOutcomeWithRegistry fuel program registry body target callerState with
                                          | .returned suffixTrace =>
                                              let combined : Trace :=
                                                { state := suffixTrace.state,
                                                  events := firstTrace.events ++
                                                    (Event.call calleeId ::
                                                      (calleeTrace.events ++ suffixTrace.events)) }
                                              .returned combined
                                          | outcome => outcome
                              | .panicked =>
                                  match cleanup with
                                  | some cleanupTarget =>
                                      cfgRunProgramOutcomeWithRegistry fuel program registry body cleanupTarget firstTrace.state
                                  | none => .panicked
                              | outcome => outcome
              | .call _ args _ none _cleanup =>
                  match lookupCallBody program body blockId with
                  | none => .refused (.unsupported
                      (callMissingBodyReason program body blockId "unresolved diverging call"))
                  | some (edge, callee) =>
                      match edge.callee with
                      | none => .refused (.unsupported "diverging call without callee")
                      | some calleeId =>
                          let callState : State :=
                            { locals := freshLocalSlots callee.locals,
                              placements := firstTrace.state.placements,
                              frameId := firstTrace.state.frameId,
                              sharedLocals := firstTrace.state.sharedLocals,
                              types := firstTrace.state.types,
                              allocations := firstTrace.state.allocations,
                              allocationCells := firstTrace.state.allocationCells,
                              provenance := firstTrace.state.provenance,
                              localTypes := callee.locals.map (fun loc => (loc.localId, loc.ty)) }
                          match bindCallCellsFresh firstTrace.state callState callee.argCount args 1 with
                          | none => .refused (.unsupported ("diverging call arguments for " ++ calleeId))
                          | some calleeState =>
                              match cfgRunProgramOutcomeWithRegistry fuel program registry callee 0 calleeState with
                              | .returned _ => .refused (.malformed "diverging call returned")
                              | outcome => outcome
              | .ret => .returned firstTrace
              | .goto target => cfgRunProgramOutcomeWithRegistry fuel program registry body target firstTrace.state
              | .switchInt _ _ _ =>
                  match terminatorStep firstTrace.state block.terminator with
                  | some (.jump target) => cfgRunProgramOutcomeWithRegistry fuel program registry body target firstTrace.state
                  | _ => .refused (.unsupported "switch operand")
              | .assert cond expected target cleanup =>
                  match operandValue firstTrace.state cond with
                  | none => .refused (.unsupported "assert condition")
                  | some value =>
                      if value == (if expected then 1 else 0) then
                        cfgRunProgramOutcomeWithRegistry fuel program registry body target firstTrace.state
                      else match cleanup with
                        | some cleanupTarget =>
                            cfgRunProgramOutcomeWithRegistry fuel program registry body cleanupTarget firstTrace.state
                        | none => .panicked
              | .drop place target _ =>
                  match dropState firstTrace.state place with
                  | none => .refused (.unsupported "drop projection")
                  | some (dropState', _) => cfgRunProgramOutcomeWithRegistry fuel program registry body target dropState'
              | .resume => .panicked
              | .unreachable => .ub "unreachable"
              | .unsupported _ => .refused (.unsupported "terminator")


def cfgRunProgramOutcome (fuel : Nat) (program : Envelope) (body : Body)
    (blockId : Nat) (state : State) : Outcome :=
  cfgRunProgramOutcomeWithRegistry fuel program emptyForeignRegistry body blockId state

section ForeignRunner

noncomputable section
open Classical

def cfgRunProgramForeign : Nat → Envelope → ForeignRegistry → Body → Nat → State →
    Option Trace
  | 0, _, _, _, _, _ => none
  | fuel + 1, program, registry, body, blockId, state => do
      let block ← blockAt body.blocks blockId
      let firstTrace ← statementsRun block.statements state
      match block.terminator with
      | .call func args destination (some target) cleanup =>
          let edge ← program.calls.find? (fun candidate =>
            candidate.caller == body.instanceId ∧ candidate.block == blockId)
          let calleeId ← edge.callee
          match registry calleeId with
          | some .noop =>
              let callerState ← writeCell firstTrace.state destination .unit
              let suffix ← cfgRunProgramForeign fuel program registry body target callerState
              let trace : Trace :=
                { state := suffix.state
                  events := firstTrace.events ++ (Event.call calleeId :: suffix.events) }
              pure trace
          | some (.allocator zeroed 2) =>
              let (size, align) ← allocatorArguments firstTrace.state args
              let choice : AllocationChoice :=
                { address := nextAllocationAddress firstTrace.state align }
              if h : allocationChoiceValid firstTrace.state size align choice then
                let (foreignState, value) := allocatorStep firstTrace.state size align zeroed choice
                let callerState ← writeCell foreignState destination value
                let suffix ← cfgRunProgramForeign fuel program registry body target callerState
                let trace : Trace :=
                  { state := suffix.state
                    events := firstTrace.events ++ (Event.call calleeId :: suffix.events) }
                pure trace
              else none
          | _ =>
              let callee ← program.bodies.find? (fun candidate =>
                candidate.instanceId == calleeId)
              let callState : State :=
                { locals := freshLocalSlots callee.locals
                  placements := firstTrace.state.placements
                  frameId := firstTrace.state.frameId
                  sharedLocals := firstTrace.state.sharedLocals
                  allocations := firstTrace.state.allocations
                  allocationCells := firstTrace.state.allocationCells
                  provenance := firstTrace.state.provenance
                  types := firstTrace.state.types
                  localTypes := callee.locals.map (fun loc => (loc.localId, loc.ty)) }
              let calleeState ← bindCallCellsFresh firstTrace.state callState callee.argCount args 1
              let calleeTrace ← cfgRunProgramForeign fuel program registry callee 0 calleeState
              let value ← returnCell calleeTrace
              let callerState ← writeCell (inheritCalleeMemory firstTrace.state calleeTrace.state)
                destination value
              let suffix ← cfgRunProgramForeign fuel program registry body target callerState
              let trace : Trace :=
                { state := suffix.state
                  events := firstTrace.events ++
                    (Event.call calleeId :: (calleeTrace.events ++ suffix.events)) }
              pure trace
      | .call _ _ _ none _ => none
      | terminator => do
          let transition ← terminatorStep firstTrace.state terminator
          match transition with
          | .ret => pure firstTrace
          | .jump next =>
              let suffix ← cfgRunProgramForeign fuel program registry body next firstTrace.state
              pure { state := suffix.state, events := firstTrace.events ++ suffix.events }
          | .drop place target _ =>
              let (dropState', event) ← dropState firstTrace.state place
              let suffix ← cfgRunProgramForeign fuel program registry body target dropState'
              pure { state := suffix.state, events := firstTrace.events ++ event :: suffix.events }

end
end ForeignRunner

inductive ProgramSteps (program : Envelope) : Body → Nat → State → Trace → Prop
  | ret {body : Body} {blockId : Nat} {state : State} {block : Block} {first : Trace}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some .ret) :
      ProgramSteps program body blockId state first
  | jump {body : Body} {blockId next : Nat} {state : State} {block : Block} {first suffix : Trace}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some (.jump next))
      (rest : ProgramSteps program body next first.state suffix) :
      ProgramSteps program body blockId state
        { state := suffix.state, events := first.events ++ suffix.events }
  | drop {body : Body} {blockId target cleanup : Nat} {state : State}
      {block : Block} {first suffix : Trace} {place : Place} {dropState' : State} {event : Event}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : terminatorStep first.state block.terminator = some (.drop place target cleanup))
      (hd : dropState first.state place = some (dropState', event))
      (rest : ProgramSteps program body target dropState' suffix) :
      ProgramSteps program body blockId state
        { state := suffix.state, events := first.events ++ event :: suffix.events }
  | call {body : Body} {blockId target : Nat} {state : State}
      {block : Block} {first calleeTrace suffix : Trace} {calleeState : State}
      {func : Operand} {args : List Operand} {destination : Place}
      {cleanup : Option Nat}
      {edge : CallEdge} {calleeId : String} {callee : Body} {value : Int}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : block.terminator = .call func args destination (some target) cleanup)
      (hl : lookupCallBody program body blockId = some (edge, callee))
      (he : edge.callee = some calleeId)
      (ha : bindCallArgs
        { placements := first.state.placements, types := first.state.types,
          allocations := first.state.allocations,
          allocationCells := first.state.allocationCells } args 1 = some calleeState)
      (hc : CfgSteps callee 0 calleeState calleeTrace)
      (hv : returnValue calleeTrace = some value)
      (rest : ProgramSteps program body target
        (setSlot (inheritCalleeMemory first.state calleeTrace.state)
          destination.localId (.value value)) suffix) :
      ProgramSteps program body blockId state
        { state := suffix.state,
          events := first.events ++ (Event.call calleeId :: (calleeTrace.events ++ suffix.events)) }

inductive ForeignProgramStep (program : Envelope) (registry : ForeignRegistry) :
    Body → Nat → State → Trace → Prop
  | allocator {body : Body} {blockId target : Nat} {state : State}
      {block : Block} {first suffix : Trace} {edge : CallEdge}
      {calleeId : String} {choice : AllocationChoice}
      {args : List Operand} {destination : Place} {cleanup : Option Nat}
      {foreignState : State} {value : Cell} {callerState : State}
      {zeroed : Bool} {size align : Nat} {func : Operand}
      (hb : blockAt body.blocks blockId = some block)
      (hs : statementsRun block.statements state = some first)
      (ht : block.terminator = .call func args destination (some target) cleanup)
      (hl : program.calls.find? (fun candidate =>
        candidate.caller == body.instanceId ∧ candidate.block == blockId) = some edge)
      (he : edge.callee = some calleeId)
      (hr : edge.resolved = true)
      (hspec : registry calleeId = some (.allocator zeroed 2))
      (ha : allocatorArguments first.state args = some (size, align))
      (hv : allocationChoiceValid first.state size align choice)
      (hf : foreignAllocatorStep first.state (.allocator zeroed 2) args choice =
        some (foreignState, value))
      (hw : writeCell foreignState destination value = some callerState)
      (rest : ProgramSteps program body target callerState suffix) :
      ForeignProgramStep program registry body blockId state
        { state := suffix.state,
          events := first.events ++ (Event.call calleeId :: suffix.events) }

theorem foreignAllocatorRun_in_step
    {program : Envelope} {registry : ForeignRegistry}
    {body : Body} {blockId target : Nat} {state : State}
    {block : Block} {first suffix : Trace} {edge : CallEdge}
    {calleeId : String} {choice : AllocationChoice}
    {args : List Operand} {destination : Place} {cleanup : Option Nat}
    {foreignState : State} {value : Cell} {callerState : State}
    {zeroed : Bool} {size align : Nat} {func : Operand}
    (hb : blockAt body.blocks blockId = some block)
    (hs : statementsRun block.statements state = some first)
    (ht : block.terminator = .call func args destination (some target) cleanup)
    (hl : program.calls.find? (fun candidate =>
      candidate.caller == body.instanceId ∧ candidate.block == blockId) = some edge)
    (he : edge.callee = some calleeId)
    (hr : edge.resolved = true)
    (hspec : registry calleeId = some (.allocator zeroed 2))
    (ha : allocatorArguments first.state args = some (size, align))
    (hv : allocationChoiceValid first.state size align choice)
    (hRun : foreignAllocatorRun registry first.state calleeId args choice =
      some (foreignState, value))
    (hw : writeCell foreignState destination value = some callerState)
    (rest : ProgramSteps program body target callerState suffix) :
    ForeignProgramStep program registry body blockId state
      { state := suffix.state,
        events := first.events ++ (Event.call calleeId :: suffix.events) } := by
  apply ForeignProgramStep.allocator hb hs ht hl he hr hspec ha hv ?_ hw rest
  simpa [foreignAllocatorRun, hspec] using hRun

def BodyInSteps (body : Body) (trace : Trace) : Prop :=
  ∃ fuel, CfgInSteps fuel body 0 {} trace

theorem cfgRun_in_steps {fuel : Nat} {body : Body} {blockId : Nat}
    {state : State} {trace : Trace} (h : cfgRun fuel body blockId state = some trace) :
    CfgInSteps fuel body blockId state trace := by
  induction fuel generalizing blockId state trace with
  | zero => simp [cfgRun] at h
  | succ fuel ih =>
      simp only [cfgRun] at h
      generalize hb : blockAt body.blocks blockId = block at h
      cases block with
      | none => simp_all
      | some block =>
          generalize hs : statementsRun block.statements state = first at h
          cases first with
          | none => simp_all
          | some firstTrace =>
              generalize ht : terminatorStep firstTrace.state block.terminator = transition at h
              cases transition with
              | none => simp_all
              | some transition =>
                  cases transition with
                  | ret =>
                      simp_all [CfgInSteps, hb, hs, ht]
                  | jump next =>
                      generalize hr : cfgRun fuel body next firstTrace.state = suffix at h
                      cases suffix with
                      | none => simp_all
                      | some suffixTrace =>
                          simp_all [CfgInSteps, hb, hs, ht]
                          have hrel := ih (blockId := next) (state := firstTrace.state) hr
                          exact ⟨suffixTrace, hrel, by simp_all⟩
                  | drop place target cleanup =>
                      generalize hd : dropState firstTrace.state place = dropped at h
                      cases dropped with
                      | none => simp_all
                      | some pair =>
                          rcases pair with ⟨dropState', event⟩
                          generalize hr : cfgRun fuel body target dropState' = suffix at h
                          cases suffix with
                          | none => simp_all
                          | some suffixTrace =>
                              have hrel := ih (blockId := target) (state := dropState') hr
                              simp only [CfgInSteps]
                              refine ⟨block, firstTrace, .drop place target cleanup, hb, hs, ht, ?_⟩
                              refine ⟨dropState', event, suffixTrace, hd, hrel, ?_⟩
                              simp [hs, ht, hd, hr] at h
                              exact h.symm

theorem cfgInSteps_to_cfgSteps {fuel : Nat} {body : Body} {blockId : Nat}
    {state : State} {trace : Trace} (h : CfgInSteps fuel body blockId state trace) :
    CfgSteps body blockId state trace := by
  induction fuel generalizing blockId state trace with
  | zero => exact False.elim h
  | succ fuel ih =>
      rcases h with ⟨block, first, transition, hb, hs, ht, hrest⟩
      cases transition with
      | ret =>
          simpa [hrest] using CfgSteps.ret hb hs ht
      | jump next =>
          rcases hrest with ⟨suffix, hrel, htrace⟩
          simpa [htrace] using CfgSteps.jump hb hs ht (ih hrel)
      | drop place target cleanup =>
          rcases hrest with ⟨dropState', event, suffix, hd, hrel, htrace⟩
          simpa [htrace] using CfgSteps.drop hb hs ht hd (ih hrel)

theorem bodyRun_in_steps {body : Body} {trace : Trace}
    (h : bodyRun body = some trace) : BodyInSteps body trace := by
  exact ⟨4096, cfgRun_in_steps h⟩

def run (program : Envelope) : Option Trace :=
  match program.bodies.find? (·.instanceId == program.entry) with
  | some body => cfgRunProgram 4096 program body 0 {}
  | none => none

def initialState (placement : Nat → Nat) (types : List TypeLayout)
    (allocations : List Allocation := []) (provenance : List (Nat × Nat) := []) : State :=
  { locals := [], placements := allocationPlacements placement allocations,
    types := types, allocations := allocations, provenance := provenance }

noncomputable def runForeignWithPlacement (placement : Nat → Nat) (registry : ForeignRegistry)
    (program : Envelope) : Option Trace :=
  match program.bodies.find? (·.instanceId == program.entry) with
  | some body => cfgRunProgramForeign 4096 program registry body 0
      { (initialState placement program.types program.allocations program.provenance) with
        localTypes := body.locals.map (fun loc => (loc.localId, loc.ty)) }
  | none => none

def runWithPlacement (placement : Nat → Nat) (program : Envelope) : Option Trace :=
  match program.bodies.find? (·.instanceId == program.entry) with
  | some body => cfgRunProgram 4096 program body 0
      { (initialState placement program.types program.allocations program.provenance) with
        localTypes := body.locals.map (fun loc => (loc.localId, loc.ty)) }
  | none => none

def runOutcome (program : Envelope) : Outcome :=
  match program.bodies.find? (·.instanceId == program.entry) with
  | some body => cfgRunProgramOutcomeWithRegistry 4096 program allocatorForeignRegistry body 0
      { (initialState (fun n => n) program.types program.allocations program.provenance) with
        localTypes := body.locals.map (fun loc => (loc.localId, loc.ty)) }
  | none => .refused (.malformed "missing entry body")

def ProgramInSteps (program : Envelope) (trace : Trace) : Prop :=
  ∃ body, program.bodies.find? (·.instanceId == program.entry) = some body ∧
    ProgramSteps program body 0 {} trace

theorem cfgRunProgram_in_steps {fuel : Nat} {program : Envelope} {body : Body}
    {blockId : Nat} {state : State} {trace : Trace}
    (h : cfgRunProgram fuel program body blockId state = some trace) :
    ProgramSteps program body blockId state trace := by
  induction fuel generalizing blockId state trace with
  | zero => simp [cfgRunProgram] at h
  | succ fuel ih =>
      simp only [cfgRunProgram] at h
      generalize hb : blockAt body.blocks blockId = block at h
      cases block with
      | none => simp_all
      | some block =>
          simp [hb] at h
          generalize hs : statementsRun block.statements state = first at h
          cases first with
          | none => simp_all
          | some firstTrace =>
              cases hterm : block.terminator with
              | call func args destination target cleanup =>
                  simp [hterm] at h
                  cases target with
                  | none => simp_all
                  | some target =>
                      generalize hl : lookupCallBody program body blockId = lookup at h
                      cases lookup with
                      | none => simp_all
                      | some pair =>
                          rcases pair with ⟨edge, callee⟩
                          cases hec : edge.callee with
                          | none => simp_all
                          | some calleeId =>
                              generalize ha : bindCallArgs
                                { placements := firstTrace.state.placements,
                                  types := firstTrace.state.types,
                                  allocations := firstTrace.state.allocations,
                                  allocationCells := firstTrace.state.allocationCells } args 1 = calleeState at h
                              cases calleeState with
                              | none => simp_all
                              | some calleeState =>
                                  generalize hc : cfgRun fuel callee 0 calleeState = calleeTrace at h
                                  cases calleeTrace with
                                  | none => simp_all
                                  | some calleeTrace =>
                                      generalize hv : returnValue calleeTrace = value at h
                                      cases value with
                                      | none => simp_all
                                      | some value =>
                                          generalize hr : cfgRunProgram fuel program body target
                                              (setSlot (inheritCalleeMemory firstTrace.state calleeTrace.state)
                                                destination.localId (.value value)) = suffix at h
                                          cases suffix with
                                          | none => simp_all
                                          | some suffixTrace =>
                                              have hcallee := cfgRun_in_steps hc
                                              have hcalleeSteps := cfgInSteps_to_cfgSteps hcallee
                                              have hrest := ih (blockId := target)
                                                (state := setSlot (inheritCalleeMemory firstTrace.state calleeTrace.state)
                                                  destination.localId (.value value)) hr
                                              have htrace :
                                                  { state := suffixTrace.state,
                                                    events := firstTrace.events ++
                                                      (Event.call calleeId ::
                                                        (calleeTrace.events ++ suffixTrace.events)) } = trace := by
                                                simpa [hterm, hl, hec, ha, hc, hv, hr] using h
                                              rw [← htrace]
                                              exact ProgramSteps.call hb hs hterm hl hec ha hcalleeSteps hv hrest
              | ret =>
                  have htrace : firstTrace = trace := by
                    simpa [hterm, terminatorStep] using h
                  rw [← htrace]
                  exact ProgramSteps.ret hb hs (by simp [hterm, terminatorStep])
              | goto target =>
                  simp [hterm, terminatorStep] at h
                  have ht : terminatorStep firstTrace.state block.terminator = some (.jump target) := by
                    simp [hterm, terminatorStep]
                  generalize hr : cfgRunProgram fuel program body target firstTrace.state = suffix at h
                  cases suffix with
                  | none => simp_all
                  | some suffixTrace =>
                      have hrest := ih (blockId := target) (state := firstTrace.state) hr
                      have htrace :
                          { state := suffixTrace.state,
                            events := firstTrace.events ++ suffixTrace.events } = trace := by
                        simpa [hr] using h
                      rw [← htrace]
                      exact ProgramSteps.jump hb hs ht hrest
              | switchInt discr branches otherwise =>
                  simp [hterm] at h
                  generalize ht0 : terminatorStep firstTrace.state
                      (Terminator.switchInt discr branches otherwise) = transition at h
                  cases transition with
                  | none => simp_all
                  | some transition =>
                      cases transition with
                      | ret =>
                          cases hv : operandValue firstTrace.state discr with
                          | none => simp [terminatorStep, hv] at ht0
                          | some value => simp [terminatorStep, hv] at ht0
                      | jump target =>
                          generalize hr : cfgRunProgram fuel program body target firstTrace.state = suffix at h
                          cases suffix with
                          | none => simp_all
                          | some suffixTrace =>
                              have hrest := ih (blockId := target) (state := firstTrace.state) hr
                              have ht : terminatorStep firstTrace.state block.terminator = some (.jump target) := by
                                simpa [hterm] using ht0
                              have htrace :
                                  { state := suffixTrace.state,
                                    events := firstTrace.events ++ suffixTrace.events } = trace := by
                                simpa [ht, hr] using h
                              rw [← htrace]
                              exact ProgramSteps.jump hb hs ht hrest
                      | drop _ _ _ =>
                          cases hv : operandValue firstTrace.state discr with
                          | none => simp [terminatorStep, hv] at ht0
                          | some value => simp [terminatorStep, hv] at ht0
              | assert cond expected target cleanup =>
                  simp [hterm] at h
                  generalize ht0 : terminatorStep firstTrace.state
                      (Terminator.assert cond expected target cleanup) = transition at h
                  cases transition with
                  | none => simp_all
                  | some transition =>
                      cases transition with
                      | ret =>
                          cases hv : operandValue firstTrace.state cond with
                          | none => simp [terminatorStep, hv] at ht0
                          | some value => simp [terminatorStep, hv] at ht0
                      | jump target =>
                          generalize hr : cfgRunProgram fuel program body target firstTrace.state = suffix at h
                          cases suffix with
                          | none => simp_all
                          | some suffixTrace =>
                              have hrest := ih (blockId := target) (state := firstTrace.state) hr
                              have ht : terminatorStep firstTrace.state block.terminator = some (.jump target) := by
                                simpa [hterm] using ht0
                              have htrace :
                                  { state := suffixTrace.state,
                                    events := firstTrace.events ++ suffixTrace.events } = trace := by
                                simpa [ht, hr] using h
                              rw [← htrace]
                              exact ProgramSteps.jump hb hs ht hrest
                      | drop _ _ _ =>
                          cases hv : operandValue firstTrace.state cond with
                          | none => simp [terminatorStep, hv] at ht0
                          | some value => simp [terminatorStep, hv] at ht0
              | drop place target cleanup =>
                  simp [hterm] at h
                  generalize ht0 : terminatorStep firstTrace.state
                      (Terminator.drop place target cleanup) = transition at h
                  cases transition with
                  | none => simp_all
                  | some transition =>
                      cases transition with
                      | ret => simp [terminatorStep] at ht0
                      | jump next => simp [terminatorStep] at ht0
                      | drop place' target' cleanup' =>
                          generalize hd : dropState firstTrace.state place' = dropped at h
                          cases dropped with
                          | none => simp_all
                          | some pair =>
                              rcases pair with ⟨dropState', event⟩
                              generalize hr : cfgRunProgram fuel program body target' dropState' = suffix at h
                              cases suffix with
                              | none => simp [hd, hr] at h
                              | some suffixTrace =>
                                  have hrest := ih (blockId := target') (state := dropState') hr
                                  have ht : terminatorStep firstTrace.state block.terminator =
                                      some (.drop place' target' cleanup') := by
                                    simpa [hterm] using ht0
                                  have htrace :
                                      { state := suffixTrace.state,
                                        events := firstTrace.events ++ event :: suffixTrace.events } = trace := by
                                    simpa [ht, hr, hd] using h
                                  rw [← htrace]
                                  exact ProgramSteps.drop hb hs ht hd hrest
              | resume => simp [hterm, terminatorStep] at h
              | unreachable => simp [hterm, terminatorStep] at h
              | unsupported kind => simp [hterm, terminatorStep] at h

theorem run_in_steps {program : Envelope} {trace : Trace}
    (h : run program = some trace) : ProgramInSteps program trace := by
  unfold run at h
  cases hfind : program.bodies.find? (·.instanceId == program.entry) with
  | none => simp [hfind] at h
  | some body =>
      simp [hfind] at h
      exact ⟨body, hfind, cfgRunProgram_in_steps h⟩

def InSteps : List Statement → State → State → List Event → Prop
  | [], initial, final, events => final = initial ∧ events = []
  | statement :: rest, initial, final, events =>
      ∃ middle event tail,
        Step initial statement middle event ∧ InSteps rest middle final tail ∧ events = event :: tail

theorem statementsRun_in_steps {statements : List Statement} {initial final : State}
    {events : List Event} (h : statementsRun statements initial = some { state := final, events }) :
    InSteps statements initial final events := by
  induction statements generalizing initial final events with
  | nil => simp [statementsRun] at h; exact ⟨h.1.symm, h.2⟩
  | cons statement rest ih =>
      simp only [statementsRun] at h
      generalize hs : statementStep initial statement = result at h
      cases result with
      | none => simp_all
      | some pair =>
          cases pair with
          | mk middle event =>
              generalize hr : statementsRun rest middle = tail at h
              cases tail with
              | none => simp_all
              | some trace =>
                  simp [Option.bind] at h
                  rw [hr] at h
                  simp at h
                  rcases h with ⟨hstate, hevents⟩
                  subst final
                  subst events
                  exact ⟨middle, event, trace.events, hs, ih hr, rfl⟩

end LeanModels.Rust
