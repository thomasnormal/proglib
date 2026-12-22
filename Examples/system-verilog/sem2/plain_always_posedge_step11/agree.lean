import LeanModels.Sv.Ingest2
import Examples.«system-verilog».sem2.case_always_ff_step11.agree

/-!
The regenerated Slang envelope retains a plain `always @(posedge clk)` as
the parser's `AlwaysEvent` node. The semantic cycle tier has no event-list
constructor yet, so it preserves that node as a loud
`ProceduralBlockSymbol:Always` refusal. The source-shaped node is pinned
separately so this guard cannot pass by dropping the event control.
-/

namespace Examples.«system-verilog».sem2.plain_always_posedge_step11.agree

open LeanModels.Sv
open LeanModels.Sv.Kernel
open Examples.«system-verilog».sem2.case_always_ff_step11.agree

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

load_design_sv2 plainAlwaysPosedgeStep11
  from "Examples/system-verilog/sem2/plain_always_posedge_step11/plain_always_posedge_step11.sv.json"

load_design_sv2 plainAlwaysKindsStep11
  from "Examples/system-verilog/sem2/plain_always_posedge_step11/plain_always_kinds_step11.sv.json"

#guard plainAlwaysPosedgeStep11.pdesign.others == []
#guard match plainAlwaysPosedgeStep11.pdesign.processes with
  | [.alwaysEvent [{ signal := "clk", edge := .posedge }] _] => true
  | _ => false
#guard match plainAlwaysPosedgeStep11.sem.processes.toList with
  | [.unsupported "ProceduralBlockSymbol:Always" msg] =>
      msg.startsWith "source-level event-controlled always is retained"
  | _ => false
#guard plainAlwaysPosedgeStep11.sem.hasUnsupported

#guard match plainAlwaysKindsStep11.pdesign.processes with
  | [.alwaysEvent [{ signal := "clk", edge := .posedge }] _,
     .alwaysFF "clk" _] => true
  | _ => false
#guard match plainAlwaysKindsStep11.sem.processes.toList with
  | [.unsupported "ProceduralBlockSymbol:Always" _, .alwaysFF "clk" _] => true
  | _ => false

/- Shared edge adapters used by the dynamic-NBA fixture and its oracle.  The
   plain event fixture remains a refusal above. -/
def requireEdge (d : Design2) : Elab1 :=
  match Elab1.ofEdgeDesign2 d with
  | .ok E => E
  | .error msg =>
      { decls := d.decls
        name := d.name
        procs := #[{ clk := "", rstn := none, body := .unsupported "edge elaboration" msg }] }

def plainEdge : Elab1 := requireEdge plainAlwaysPosedgeStep11.sem
def kindsEdge : Elab1 := requireEdge plainAlwaysKindsStep11.sem

def plainNames : List String := ["q", "q_copy"]
def plainInputs : List SvState :=
  [[("en", .ofNat 1 0), ("d", .ofNat 4 9)],
   [("en", .ofNat 1 1), ("d", .ofNat 4 6)],
   [("en", ⟨#[.lx]⟩), ("d", .ofNat 4 3)],
   [("en", ⟨#[.lz]⟩), ("d", ⟨#[.lz, .lz, .lz, .lz]⟩)],
   [("en", .ofNat 1 1), ("d", ⟨#[.l1, .l0, .lz, .lx]⟩)]]

def kindsNames : List String := ["q", "q_old", "q_case"]
def kindsInputs : List SvState :=
  [[("sel", .ofNat 2 0), ("d", .ofNat 4 0)],
   [("sel", ⟨#[.lx, .l1]⟩), ("d", .ofNat 4 3)],
   [("sel", ⟨#[.lz, .l1]⟩), ("d", ⟨#[.l1, .l0, .lz, .lx]⟩)],
   [("sel", .ofNat 2 0), ("d", ⟨#[.lz, .lz, .lz, .lz]⟩)],
   [("sel", .ofNat 2 3), ("d", .ofNat 4 10)],
   [("sel", .ofNat 2 0), ("d", .ofNat 4 6)]]

def sampledSlots (E : Elab1) (names : List String) :
    Config1 → List (SvState × Bool) → Option (List (List String))
  | _, [] => some []
  | c, (entry, sample) :: rest => do
      let c' ← close E c entry
      let rows ← sampledSlots E names c' rest
      pure (if sample then showRow E names c' :: rows else rows)

@[noinline] def storeFromValues (values : List Val) (fallback : Store) : Store :=
  fun x => match x.path with
    | [] => match values[x.decl]? with
      | some v => v
      | none => fallback x
    | _ :: _ => fallback x

theorem storeFromValues_eq (E : Elab1) (s : Store) :
    storeFromValues ((List.range E.decls.size).map fun i => s { decl := i }) s = s := by
  funext ⟨path, i⟩
  cases path with
  | cons a rest => rfl
  | nil =>
      by_cases hi : i < E.decls.size <;>
        simp [storeFromValues, hi]

@[noinline] def cacheConfig (E : Elab1) (c : Config1) : Config1 :=
  let values := (List.range E.decls.size).map fun i => c.store { decl := i }
  { c with store := storeFromValues values c.store }

theorem cacheConfig_eq (E : Elab1) (c : Config1) : cacheConfig E c = c := by
  cases c
  simp only [cacheConfig, storeFromValues_eq]

def cachedClose (E : Elab1) (c : Config1) (entry : SvState) : Option Config1 :=
  (close E c entry).map (cacheConfig E)

theorem cachedClose_eq (E : Elab1) (c : Config1) (entry : SvState) :
    cachedClose E c entry = close E c entry := by
  unfold cachedClose
  cases hc : close E c entry with
  | none => rfl
  | some c' => simp only [Option.map_some, cacheConfig_eq]

def sampledSlotsCached (E : Elab1) (names : List String) :
    Config1 → List (SvState × Bool) → Option (List (List String))
  | _, [] => some []
  | c, (entry, sample) :: rest => do
      let c' ← cachedClose E c entry
      let rows ← sampledSlotsCached E names c' rest
      pure (if sample then showRow E names c' :: rows else rows)

def kindsSlots : List (SvState × Bool) :=
  kindsInputs.flatMap (fun entry =>
    [(SvState.set entry "clk" (.ofNat 1 0), false),
     ([ ("clk", .ofNat 1 1) ], true)]) ++
  [([("clk", .ofNat 1 0)], false),
   ([("clk", ⟨#[.lx]⟩), ("sel", .ofNat 2 0), ("d", .ofNat 4 9)], true),
   ([("clk", ⟨#[.lz]⟩), ("d", .ofNat 4 1)], true),
   ([("clk", .ofNat 1 1), ("d", .ofNat 4 5)], true),
   ([("clk", ⟨#[.lx]⟩), ("d", .ofNat 4 15)], true),
   ([("clk", .ofNat 1 1), ("d", ⟨#[.lz, .lz, .lz, .lz]⟩)], true),
   ([("clk", .ofNat 1 0)], false),
   ([("clk", ⟨#[.lz]⟩), ("d", .ofNat 4 3)], true)]

end Examples.«system-verilog».sem2.plain_always_posedge_step11.agree
