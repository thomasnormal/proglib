#!/usr/bin/env bash
# tools/sv_prepush.sh — the SV lane's pre-push, as a THIN CALLER of tools/ci.sh.
#
# It runs exactly CI's phases for the files this branch changed, from the one
# phase list (tools/ci_phases.tsv), and prints which phases it ran:
#   1. the Lean build: LeanModels, the SV push gate (tools/sv_push_gate.txt) when
#      LeanModels/Sv or extractors/sv changed, CI's SV Examples targets that the
#      change can reach, and the SV smoke set (tools/sv_smoke_targets.txt), so it
#      never builds zero examples (`tools/ci.sh --list-targets --lane sv --changed-from`);
#   2. CI's fast phases of the sv and infra lanes (`tools/ci.sh --fast --lane sv
#      --lane infra --changed-from`), judged against tools/ci_known_red.tsv.
# --full adds whole-corpus envelope sweeps (no --changed-from for the envelope
# phases); --quick skips the push gate's Examples (the library modules stay).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE=auto
case "${1:-}" in
  "") ;;
  --quick) MODE=quick ;;
  --full) MODE=full ;;
  --help|-h)
    cat <<'USAGE'
Usage: tools/sv_prepush.sh [--quick|--full]

Runs CI's own phases (tools/ci.sh) for the files changed against SV_PREPUSH_BASE
(default origin/master; a base that does not resolve is an error):
  * builds LeanModels, the SV push gate when LeanModels/Sv or extractors/sv changed
    (--quick: its library modules only), CI's SV Examples the change can reach, and
    the SV smoke set (tools/sv_smoke_targets.txt);
  * runs `tools/ci.sh --fast --lane sv --lane infra --changed-from BASE`.
Without a mode, --full is selected when extractors/sv changed and --quick otherwise.
--full sweeps every envelope instead of the changed ones.
USAGE
    exit 0
    ;;
  *)
    echo "sv_prepush: unknown option $1 (use --quick or --full)" >&2
    exit 2
    ;;
esac

TMPDIR="${TMPDIR:-/tmp}"
export TMPDIR
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
RUN_TMP="$(mktemp -d "$TMPDIR/sv-prepush.XXXXXX")"
trap 'rm -rf "$RUN_TMP"' EXIT

BASE="${SV_PREPUSH_BASE:-origin/master}"
if ! git rev-parse --verify --quiet "$BASE^{commit}" >/dev/null; then
  echo "sv_prepush: base '$BASE' does not resolve to a commit; fetch it, or set SV_PREPUSH_BASE to the commit this branch will be pushed onto" >&2
  exit 2
fi
CHANGED_TEXT="$(python3 tools/ci_known_red.py changed --base "$BASE" --worktree)"
extractor_changed=0
grep -q '^extractors/sv/' <<<"$CHANGED_TEXT" && extractor_changed=1
sv_changed=0
grep -qE '^(LeanModels/Sv/|extractors/sv/)' <<<"$CHANGED_TEXT" && sv_changed=1
sv_paths="$(printf '%s\n' "$CHANGED_TEXT" | grep '^LeanModels/Sv/.*\.lean$' || true)"
if [ "$MODE" = auto ]; then
  if ((extractor_changed)); then MODE=full; else MODE=quick; fi
elif [ "$MODE" = quick ] && ((extractor_changed)); then
  echo "sv_prepush: --quick is not valid when extractors/sv changed; use --full" >&2
  exit 2
fi

# ---------------------------------------------------------------- 1. LEAN
# CI's target list for the lane, narrowed to what the change can reach, plus
# the lane's own push gate (its header: every LeanModels/Sv or extractors/sv
# commit builds it).  The build itself stays here, as before: tools/ci.sh never
# runs Lean off a CI runner (A11).
mapfile -t CI_TARGETS < <(bash tools/ci.sh --list-targets --lane sv --changed-from "$BASE")
# Keep the reverse-dependency expansion local to this pre-push entry point as
# well as in ci.sh.  A changed SV module can have importers outside the
# changed directory, and those importers are the targets that expose a loader
# break.  `check_sv_chain.sh` walks the complete transitive import graph.
if ((sv_changed)) && [[ -n "$sv_paths" ]]; then
  mapfile -t SV_DEP_MODULES < <(bash tools/check_sv_chain.sh --dependents $sv_paths)
  for dep in "${SV_DEP_MODULES[@]}"; do
    case "$dep" in
      Examples.«system-verilog».*)
        rel="${dep#Examples.«system-verilog».}"
        CI_TARGETS+=("Examples/system-verilog/${rel//./\/}.lean")
        ;;
      LeanModels.*)
        CI_TARGETS+=("${dep//./\/}.lean")
        ;;
    esac
  done
fi
GATE=()
if ((sv_changed)); then
  if [ "$MODE" = quick ]; then
    mapfile -t GATE < <(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_push_gate.txt | grep '^LeanModels\.' | sort -u || true)
  else
    mapfile -t GATE < <(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_push_gate.txt | sort -u || true)
  fi
fi
mapfile -t TARGETS < <(printf '%s\n' "${CI_TARGETS[@]}" ${GATE[@]+"${GATE[@]}"} | grep . | sort -u)
examples="$(printf '%s\n' "${TARGETS[@]}" | grep -c '^Examples/' || true)"
library="$(( ${#TARGETS[@]} - examples ))"
smoke="$(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_smoke_targets.txt | grep -cxFf - <(printf '%s\n' "${TARGETS[@]}") || true)"
echo "sv_prepush: Lean targets: $library library/executable, $examples Examples ($smoke of them the smoke set; CI's list for lane sv, changed since $BASE, plus the push gate)"
lean_result=ok
if ! LEAN_NUM_THREADS="$LEAN_NUM_THREADS" nice -n 19 lake build "${TARGETS[@]}" >"$RUN_TMP/lean.log" 2>&1; then
  lean_result=FAIL
  cat "$RUN_TMP/lean.log" >&2
fi

# ---------------------------------------------------------------- 2. CI PHASES
ci_args=(--fast --lane sv --lane infra --results "$RUN_TMP/results")
[ "$MODE" = full ] || ci_args+=(--changed-from "$BASE")
echo "sv_prepush: phases: $(bash tools/ci.sh --list --fast --lane sv --lane infra | cut -f1 | paste -sd' ')"
phases_result=ok
bash tools/ci.sh "${ci_args[@]}" || phases_result=FAIL

commit="$(git rev-parse --short HEAD)"
echo "SV-PREPUSH $commit mode $MODE lean $lean_result (${#TARGETS[@]} targets, $examples Examples) phases $phases_result (tools/ci.sh ${ci_args[*]})"
[ "$lean_result" = ok ] && [ "$phases_result" = ok ]
