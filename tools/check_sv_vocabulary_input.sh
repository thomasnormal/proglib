#!/usr/bin/env bash
# Run from the repository root, including after a register-only edit.
# Compare the compiled reader with the file without cleaning the build.
set -euo pipefail
lake build LeanModels.Sv.UnsupportedKind
lake env lean --stdin <<'LEAN'
import LeanModels.Sv.UnsupportedKind
open LeanModels.Sv

#eval show IO Unit from do
  let lines ← IO.FS.lines "extractors/sv/unsupported_kinds.txt"
  let expected := lines.toList.filter fun s =>
    !s.isEmpty && !s.startsWith "#" && !s.startsWith "@prefix "
  let prefixes := lines.toList.filterMap fun s =>
    if s.startsWith "@prefix " then some (s.drop 8).toString else none
  unless expected == literalUnsupportedKinds do
    throw (IO.userError "the compiled SystemVerilog refusal literals are stale")
  unless prefixes == dynamicUnsupportedPrefixes do
    throw (IO.userError "the compiled SystemVerilog refusal prefixes are stale")
  IO.println s!"Checked {expected.length} literal refusal kinds and {prefixes.length} prefixes"
LEAN
