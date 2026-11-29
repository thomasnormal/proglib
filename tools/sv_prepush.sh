#!/usr/bin/env bash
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

Without a mode, --full is selected when extractors/sv changed and --quick otherwise.
--quick runs the library, changed-file dependents, extractor tests, refusal register,
and private-name checks. --full adds whole-corpus envelope freshness and round-trip.
Changed files are counted against SV_PREPUSH_BASE (default origin/master); a base that
does not resolve is an error.
USAGE
    exit 0
    ;;
  *)
    echo "sv_prepush: unknown option $1 (use --quick or --full)" >&2
    exit 2
    ;;
esac

RUN_TMP="$(mktemp -d "${TMPDIR:-/tmp}/sv-prepush.XXXXXX")"
trap 'rm -rf "$RUN_TMP"' EXIT
TMPDIR="${TMPDIR:-/tmp}"
export TMPDIR
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

mapfile -t LIB < <(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_push_gate.txt | grep '^LeanModels\.' | sort -u || true)
mapfile -t GATE < <(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_push_gate.txt | sort -u || true)

BASE="${SV_PREPUSH_BASE:-origin/master}"
if ! git rev-parse --verify --quiet "$BASE^{commit}" >/dev/null; then
  echo "sv_prepush: base '$BASE' does not resolve to a commit; fetch it, or set SV_PREPUSH_BASE to the commit this branch will be pushed onto" >&2
  exit 2
fi
mapfile -t CHANGED < <(
  {
    git diff --name-only "$BASE"...HEAD
    git diff --name-only
    git ls-files --others --exclude-standard
  } | sort -u
)
CHANGED_TEXT="$(printf '%s\n' "${CHANGED[@]}")"
extractor_changed=0
if grep -q '^extractors/sv/' <<<"$CHANGED_TEXT"; then
  extractor_changed=1
fi
if [ "$MODE" = auto ]; then
  if ((extractor_changed)); then MODE=full; else MODE=quick; fi
elif [ "$MODE" = quick ] && ((extractor_changed)); then
  echo "sv_prepush: --quick is not valid when extractors/sv changed; use --full" >&2
  exit 2
fi

build() {
  LEAN_NUM_THREADS="$LEAN_NUM_THREADS" nice -n 19 lake build "$@"
}

lib_total=$(( ${#LIB[@]} + 1 ))
lib_pass=0
if build LeanModels "${LIB[@]}" >"$RUN_TMP/lib.log" 2>&1; then
  lib_pass=1
else
  cat "$RUN_TMP/lib.log" >&2
fi

# Build only gate entries that import a changed source file.  The complete
# library list above is always built; extractor changes have no Lean importers.
# A gate line is a module name (LeanModels.Sv.X) or an Examples file path; compare both as module names.
gate_module() {
  local m="${1%.lean}"
  if [ "$m" != "$1" ]; then
    m="${m//\//.}"
    m="${m/Examples.system-verilog/Examples.«system-verilog»}"
  fi
  printf '%s\n' "$m"
}
target_names=()
mapfile -t SV_CHANGED < <(printf '%s\n' "$CHANGED_TEXT" | grep '^LeanModels/Sv/.*\.lean$' || true)
if ((${#SV_CHANGED[@]})); then
  mapfile -t IMPORTERS < <(bash tools/check_sv_chain.sh --dependents "${SV_CHANGED[@]}" || true)
  IMPORTERS_TEXT="$(printf '%s\n' "${IMPORTERS[@]}")"
  for target in "${GATE[@]}"; do
    if grep -Fxq "$(gate_module "$target")" <<<"$IMPORTERS_TEXT"; then
      target_names+=("$target")
    fi
  done
fi
while IFS= read -r path; do
  [ -n "$path" ] || continue
  module="${path%.lean}"
  module="${module//\//.}"
  module="${module/Examples.system-verilog/Examples.«system-verilog»}"
  for target in "${GATE[@]}"; do
    if [ "$(gate_module "$target")" = "$module" ]; then
      target_names+=("$target")
    fi
  done
done < <(printf '%s\n' "$CHANGED_TEXT" | grep '^Examples/system-verilog/.*\.lean$' || true)
mapfile -t target_names < <(printf '%s\n' "${target_names[@]}" | grep . | sort -u || true)

target_total=${#target_names[@]}
target_pass=1
if ((target_total)); then
  if ! build "${target_names[@]}" >"$RUN_TMP/targets.log" 2>&1; then
    target_pass=0
    cat "$RUN_TMP/targets.log" >&2
  fi
fi

tests_pass=1
if ! python3 -m unittest discover -s extractors/sv -p 'test*.py' >"$RUN_TMP/tests.log" 2>&1; then
  tests_pass=0
  cat "$RUN_TMP/tests.log" >&2
fi

register_pass=1
if ! python3 tools/gen_sv_refusals.py --check >"$RUN_TMP/register.log" 2>&1; then
  register_pass=0
  cat "$RUN_TMP/register.log" >&2
fi

names_pass=1
names_output="$(python3 tools/check_private_names.py 2>&1 || names_pass=0; true)"
printf '%s\n' "$names_output"
if ! printf '%s\n' "$names_output" | grep -Fq '0 finding(s)'; then
  names_pass=0
fi

fresh_pass=1
fresh_good=0
fresh_total=0
roundtrip_pass=1
roundtrip_good=0
roundtrip_total=0
if [ "$MODE" = full ]; then
  fresh_log="$RUN_TMP/fresh.log"
  if ! python3 harness/envelope_fresh.py --tier sv >"$fresh_log" 2>&1; then fresh_pass=0; fi
  cat "$fresh_log"
  fresh_line="$(grep '^envelope_fresh\[sv\]:' "$fresh_log" || true)"
  fresh_good="$(printf '%s\n' "$fresh_line" | sed -n 's/.*FRESH \([0-9][0-9]*\).*/\1/p')"
  fresh_good="${fresh_good:-0}"
  fresh_total="$(printf '%s\n' "$fresh_line" | (grep -oE '[A-Z-]+ [0-9]+' || true) | awk '{total += $2} END {print total + 0}')"

  roundtrip_log="$RUN_TMP/roundtrip.log"
  if ! python3 harness/sv_round_trip.py >"$roundtrip_log" 2>&1; then roundtrip_pass=0; fi
  cat "$roundtrip_log"
  roundtrip_line="$(grep '^MATCH ' "$roundtrip_log" || true)"
  roundtrip_envelopes="$(sed -n 's/^[0-9][0-9]* live of \([0-9][0-9]*\) envelopes.*/\1/p' "$roundtrip_log")"
  roundtrip_good="$(printf '%s\n' "$roundtrip_line" | sed -n 's/^MATCH \([0-9][0-9]*\).*/\1/p')"
  roundtrip_good="${roundtrip_good:-0}"
  roundtrip_total="${roundtrip_envelopes:-0}"
fi

commit="$(git rev-parse --short HEAD)"
lib_result="$lib_total/$lib_total"
[ "$lib_pass" -eq 1 ] || lib_result="FAIL/$lib_total"
target_result="$target_pass/$target_total"
if ((target_total == 0)); then target_result="0/0"; elif [ "$target_pass" -eq 1 ]; then target_result="$target_total/$target_total"; else target_result="FAIL/$target_total"; fi
tests_result=ok; [ "$tests_pass" -eq 1 ] || tests_result=FAIL
register_result=ok; [ "$register_pass" -eq 1 ] || register_result=FAIL
names_result=0; [ "$names_pass" -eq 1 ] || names_result=FAIL
if [ "$MODE" = full ]; then
  fresh_result="$fresh_good/$fresh_total"; [ "$fresh_pass" -eq 1 ] || fresh_result=FAIL
  roundtrip_result="$roundtrip_good/$roundtrip_total"; [ "$roundtrip_pass" -eq 1 ] || roundtrip_result=FAIL
else
  fresh_result=skipped
  roundtrip_result=skipped
fi
summary="SV-PREPUSH $commit lib $lib_result targets $target_result tests $tests_result register $register_result names $names_result fresh $fresh_result roundtrip $roundtrip_result"
echo "$summary"

if ((lib_pass == 0 || target_pass == 0 || tests_pass == 0 || register_pass == 0 || names_pass == 0 || fresh_pass == 0 || roundtrip_pass == 0)); then
  exit 1
fi
