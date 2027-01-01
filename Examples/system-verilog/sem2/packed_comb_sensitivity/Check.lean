import LeanModels.Sv.Ingest2
open LeanModels.Sv LeanModels.Sv.Kernel

/- IEEE 1800-2023 §§9.2.2.2.1, 11.5.1. Check both canonical execution
paths against the externally driven packed element at every binding. -/
def checkCopy (d : CoreMemDesign) (n : Nat) (words : List String) : IO Unit := do
  let .ok initial := d.initialState | throw (IO.userError s!"{d.name} N={n} startup failed")
  for route in [false, true] do
    let mut st := initial
    let mut errors := 0
    for word in words do
      let some x := LVec.ofString? word | throw (IO.userError word)
      let input := [("a", x)]
      let next := if route then d.stepRoute st input else d.step st input
      match next with
      | .timeout => throw (IO.userError s!"{d.name} N={n} timed out")
      | .unsupported why => throw (IO.userError s!"{d.name} N={n} refused {why}")
      | .ok t =>
        st := t
        let v := d.scalar.view t.scalar
        unless SvState.lookup v "y" == some x do
          if errors == 0 then
            IO.println s!"{d.name} N={n} route={route} a={word} y={SvState.showSignal v "y"}"
          errors := errors + 1
    IO.println s!"CHECK {d.name} N={n} route={route} rows={words.length} errors={errors}"

def main (paths : List String) : IO Unit := do
  for path in paths do
    let (pd, _) ← IO.ofExcept (loadHierString (← IO.FS.readFile path))
    for n in [1, 2, 3] do
      let .ok d := PDesign.instantiateE2 pd [Int.ofNat n]
        | throw (IO.userError s!"{pd.name} N={n} elaboration failed")
      -- Check the mask itself. A whole-root wakeup can hide a missed
      -- exclusion while still producing correct output pins.
      if ["explicit_comb", "packed_range", "packed_whole", "packed_swap"].contains d.name then
        let lo := if d.name == "packed_swap" then n else 0
        let expected : List Expr2 := [.slice (.ident "r") lo n]
        unless d.compiledCombReads.toList.contains (some expected) do
          throw (IO.userError s!"{d.name} N={n} wrong packed sensitivity")
      let words := (List.range n).foldl
        (fun acc _ => acc.flatMap fun p => ["0", "1", "x", "z"].map (p ++ ·)) [""]
      checkCopy d n words
      checkCopy { d with compiledCombReads := #[] } n words
