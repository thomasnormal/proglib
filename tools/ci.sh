#!/usr/bin/env bash
# tools/ci.sh — the full local CI for proglib. Run from anywhere; exits
# nonzero if any present component fails. Components that are not yet built
# (docs checker, notebooks, SV harness) are reported as SKIP, not silently
# omitted — so the summary always states what was and wasn't verified.
#
# ONE PHASE LIST FOR CI AND FOR EVERY LANE'S PRE-PUSH (2026-12).  Each phase
# below is registered once; tools/ci_phases.tsv gives it a CLASS (`fast`: no
# Lean, no built runner, no simulator; `long`: everything else) and a LANE.
# The GitHub workflow and the lanes' pre-push scripts select from this one
# list instead of keeping their own:
#
#   tools/ci.sh                    every phase (the long CI job, twice a day)
#   tools/ci.sh --fast             the fast phases (every push to master)
#   tools/ci.sh --long             the long phases
#   tools/ci.sh --lane sv          the phases of one lane (repeatable; combines
#                                  with --fast/--long)
#   tools/ci.sh --phase NAME       exactly that phase (repeatable)
#   tools/ci.sh --changed-from REV limit the envelope phases to envelopes whose
#                                  envelope, source or extractor changed since REV
#   tools/ci.sh --results DIR      per-phase logs and verdicts in DIR (default: a
#                                  fresh directory under $TMPDIR, printed)
#   tools/ci.sh --verbose          also stream each phase's output to the console
#   tools/ci.sh --list             print the selected phases, run nothing
#   tools/ci.sh --list-targets     print the Lean targets lake-build would build
#                                  for the selection, run nothing
#
# ONE VERDICT PER PHASE.  Each phase's output goes to DIR/<phase>.log; the
# console gets one line per phase (and the log's tail when it fails).  The
# verdict is judged against tools/ci_known_red.tsv by tools/ci_known_red.py:
# a red that is not in that file fails the run, and so does an entry of that
# file whose item is now green.  The exit status is that judgement.
set -u
cd "$(dirname "$0")/.."

# ---------------------------------------------------------------- SAFETY
# 2026-08-23: `bash tools/ci.sh --self-test` ran the ENTIRE CI, because this
# script ignored unknown arguments — and its tool-self-test step then invoked
# ci.sh again, which invoked `lake build` with default parallelism, no nice and
# no ticket, in a clone whose cache was cold.  Twenty minutes of mathlib and
# load ~30 on Thomas's machine.
#
# Three layers, because the incident used the one path that had none:
#
#   1. THIS SCRIPT TAKES NO ARGUMENTS.  Ignoring an unknown flag is how a
#      self-test request became a full build.
#   2. AN ENVIRONMENT SENTINEL, not an argv check.  `LS_CI_SELF_TEST` is
#      inherited by EVERY descendant at any depth and through any argv, which
#      is exactly what an argv or filename guard cannot do.
#   3. THE SELF-TEST STUBS `lake`.  Under the sentinel, PATH is prefixed with a
#      no-op `lake` that refuses loudly, so a self-test CANNOT reach a real
#      build even if a future edit re-introduces a call.  A11: any lake
#      invocation needs a ticket or a stub, and a self-test has no ticket.
# An ALLOWLIST, and anything outside it still refuses.  The defect was never
# that a flag existed; it was that an unknown flag was IGNORED.
REQUIRE_BUILD=0
VERIFY_GUARDS=0
PYTHON_ONLY=0
NO_BUILD=0
SEL_CLASS=""
SEL_LANES=()
SEL_PHASES=()
CHANGED_FROM=""
RESULTS_ARG=""
VERBOSE=0
LIST=0
LIST_TARGETS=0
# THE DRIVER'S STATE IS NOT ENVIRONMENT.  The workflow exports CI_RESULTS to its
# steps, and a name that arrives exported stays exported when this script assigns
# it, so every phase's processes inherited the driver's own state: the copy of
# `step` that tools/test_cpp_ci.py runs in a shell of its own took the results
# path for its own and called ci_record, which only this script defines (run
# 46687350938, six failures).  None of these is read from the environment, so
# none is passed on to it.
export -n CI_RESULTS CI_FILTER CI_ALL_PHASES VERBOSE 2>/dev/null || true
while [ "$#" -gt 0 ]; do
  case "$1" in
    --require-build) REQUIRE_BUILD=1; shift ;;
    --verify-guards) VERIFY_GUARDS=1; shift ;;
    --python-only) PYTHON_ONLY=1; shift ;;
    --no-build) NO_BUILD=1; shift ;;
    --fast) SEL_CLASS=fast; shift ;;
    --long) SEL_CLASS=long; shift ;;
    --verbose) VERBOSE=1; shift ;;
    --list) LIST=1; shift ;;
    --list-targets) LIST_TARGETS=1; shift ;;
    --lane)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "ci.sh: flag $1 needs a value" >&2; exit 2; }
      SEL_LANES+=("$2"); shift 2 ;;
    --phase)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "ci.sh: flag $1 needs a value" >&2; exit 2; }
      SEL_PHASES+=("$2"); shift 2 ;;
    --changed-from)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "ci.sh: flag $1 needs a value" >&2; exit 2; }
      CHANGED_FROM="$2"; shift 2 ;;
    --results)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "ci.sh: flag $1 needs a value" >&2; exit 2; }
      RESULTS_ARG="$2"; shift 2 ;;
    *)
      echo "ci.sh: unknown argument (got: $*)" >&2
      echo "  Accepted: --require-build, --verify-guards, --python-only, --fast, --long," >&2
      echo "  --lane NAME, --phase NAME, --changed-from REV, --results DIR, --verbose," >&2
      echo "  --list, --list-targets." >&2
      echo "  --no-build is available only with --python-only. For a tool's own" >&2
      echo "  refusal paths use 'bash tools/<tool>.sh --self-test' directly." >&2
      exit 2 ;;
  esac
done

if [ "$NO_BUILD" = 1 ] && [ "$PYTHON_ONLY" != 1 ]; then
  echo "ci.sh: --no-build requires --python-only" >&2
  exit 2
fi
if [ "$PYTHON_ONLY" = 1 ] && [ "$VERIFY_GUARDS" = 1 ]; then
  echo "ci.sh: --python-only cannot be combined with --verify-guards" >&2
  exit 2
fi
if [ "$PYTHON_ONLY" = 1 ] && { [ -n "$SEL_CLASS" ] || [ "${#SEL_LANES[@]}" -gt 0 ] || \
     [ "${#SEL_PHASES[@]}" -gt 0 ] || [ -n "$CHANGED_FROM" ] || [ -n "$RESULTS_ARG" ]; }; then
  echo "ci.sh: --python-only is tools/check_python.py's scope and takes none of the" >&2
  echo "  phase-selection flags; use --lane python for CI's Python phases" >&2
  exit 2
fi

if [ -n "${LS_CI_SELF_TEST:-}" ]; then
  echo "ci.sh: REFUSING — LS_CI_SELF_TEST is already set in this environment," >&2
  echo "  so this is a re-entry from a self-test.  CI does not run inside CI," >&2
  echo "  and a build started here would carry no ticket (A11)." >&2
  exit 2
fi

if [ "$PYTHON_ONLY" = 1 ]; then
  set --
  if [ "$REQUIRE_BUILD" = 1 ]; then set -- "$@" --require-build; fi
  if [ "$NO_BUILD" = 1 ]; then set -- "$@" --no-build; fi
  exec python3 tools/check_python.py "$@"
fi

# ---------------------------------------------------------------- SELECTION
# THE ONE PHASE TABLE.  Every phase this file registers has a row in
# tools/ci_phases.tsv (phase, class, lane); `tools/ci_known_red.py validate`
# fails when the two disagree, so a new phase cannot silently fall out of
# every selection.  With no selection flag every phase runs, as before.
PHASE_TABLE=tools/ci_phases.tsv
if [ ! -r "$PHASE_TABLE" ]; then
  echo "ci.sh: $PHASE_TABLE is missing; it is the one phase list CI and pre-push read" >&2
  exit 2
fi
declare -A PHASE_CLASS=() PHASE_LANE=()
PHASE_ORDER=()
while IFS=$'\t' read -r p c l _rest; do
  case "$p" in ''|'#'*) continue ;; esac
  PHASE_CLASS[$p]="$c"; PHASE_LANE[$p]="$l"; PHASE_ORDER+=("$p")
done < "$PHASE_TABLE"
CI_ALL_PHASES=" ${PHASE_ORDER[*]} "
for l in ${SEL_LANES[@]+"${SEL_LANES[@]}"}; do
  case " ${PHASE_LANE[*]} " in *" $l "*) ;; *)
    echo "ci.sh: no phase has lane '$l' (lanes: $(printf '%s\n' "${PHASE_LANE[@]}" | sort -u | paste -sd' '))" >&2
    exit 2 ;;
  esac
done
for p in ${SEL_PHASES[@]+"${SEL_PHASES[@]}"}; do
  case "$CI_ALL_PHASES" in *" $p "*) ;; *)
    echo "ci.sh: no phase named '$p' in $PHASE_TABLE" >&2; exit 2 ;;
  esac
done
if [ "$VERIFY_GUARDS" = 1 ] && { [ -n "$SEL_CLASS" ] || [ "${#SEL_LANES[@]}" -gt 0 ] || \
     [ "${#SEL_PHASES[@]}" -gt 0 ] || [ -n "$CHANGED_FROM" ]; }; then
  echo "ci.sh: --verify-guards drives the real step functions and takes no selection" >&2
  exit 2
fi
# CI_FILTER is " name name ... " when a selection was asked for (never empty
# then, even when nothing matched), and empty for "every phase".
CI_FILTER=""
if [ -n "$SEL_CLASS" ] || [ "${#SEL_LANES[@]}" -gt 0 ] || [ "${#SEL_PHASES[@]}" -gt 0 ]; then
  CI_FILTER=" "
  for p in "${PHASE_ORDER[@]}"; do
    want=0
    if [ -n "$SEL_CLASS" ] || [ "${#SEL_LANES[@]}" -gt 0 ]; then
      want=1
      [ -z "$SEL_CLASS" ] || [ "${PHASE_CLASS[$p]}" = "$SEL_CLASS" ] || want=0
      if [ "$want" = 1 ] && [ "${#SEL_LANES[@]}" -gt 0 ]; then
        case " ${SEL_LANES[*]} " in *" ${PHASE_LANE[$p]} "*) ;; *) want=0 ;; esac
      fi
    fi
    # These two guards protect the repository and therefore apply to every
    # fast lane selection. A lane-specific fast invocation must not be able
    # to omit conflict markers or private-name leakage checks.
    if [ "$SEL_CLASS" = fast ] && [ "${#SEL_LANES[@]}" -gt 0 ] &&
       { [ "$p" = conflict-markers ] || [ "$p" = private-names ]; }; then
      want=1
    fi
    case " ${SEL_PHASES[*]+${SEL_PHASES[*]}} " in *" $p "*) want=1 ;; esac
    [ "$want" = 1 ] && CI_FILTER+="$p "
  done
fi
ci_wants() { # ci_wants <phase>... -> 0 when any of them is selected
  [ -n "${CI_FILTER:-}" ] || return 0
  local p
  for p in "$@"; do case "$CI_FILTER" in *" $p "*) return 0 ;; esac; done
  return 1
}
CI_RESULTS=""          # set just before the phases run (after --verify-guards)
ran=()

# Record one phase's verdict (results mode only); prints one console line.
ci_record() { # ci_record <phase> <rc> <log> <seconds>
  local scope=()
  [ -e "$CI_RESULTS/$1.scope" ] && scope=(--scope "$CI_RESULTS/$1.scope")
  python3 tools/ci_known_red.py record --results "$CI_RESULTS" --phase "$1" \
    --rc "$2" --log "$3" --seconds "$4" ${scope[@]+"${scope[@]}"} \
    || echo "    ci_known_red.py could not record $1"
  ran+=("$1")
  if [ "$2" = 0 ]; then
    echo "    [$1] PASS in ${4}s"
  else
    echo "    [$1] FAIL (exit $2) in ${4}s; log: $3; its last lines:"
    tail -n 20 "$3" | sed 's/^/    | /'
  fi
}
# A phase decided without running a command (a SKIP, or a missing gate file).
ci_note() { # ci_note <phase> <skip|fail> <message>
  [ -n "$CI_RESULTS" ] || return 0
  case "$2" in
    skip) python3 tools/ci_known_red.py skip --results "$CI_RESULTS" --phase "$1" \
            --reason "$3" || true
          ran+=("$1") ;;
    fail) printf '%s\n' "$3" > "$CI_RESULTS/$1.log"
          ci_record "$1" 1 "$CI_RESULTS/$1.log" 0 ;;
  esac
}

pass=(); fail=(); skip=()
step() { # step <name> <command...>
  local name="$1"; shift
  if [ -n "${CI_FILTER:-}" ]; then
    case "${CI_ALL_PHASES:-} " in
      *" $name "*) case "$CI_FILTER" in *" $name "*) ;; *) return 0 ;; esac ;;
      *) echo "=== [$name] FAIL — not in tools/ci_phases.tsv, so no selection reaches it"
         fail+=("$name"); return 0 ;;
    esac
  fi
  echo "=== [$name] $*"
  if [ -z "${CI_RESULTS:-}" ]; then
    if "$@"; then pass+=("$name"); else fail+=("$name"); fi
    return 0
  fi
  local log="$CI_RESULTS/$name.log" t0="$SECONDS" rc=0
  if [ "${VERBOSE:-0}" = 1 ]; then
    "$@" 2>&1 | tee "$log"; rc="${PIPESTATUS[0]}"
  else
    "$@" > "$log" 2>&1 || rc=$?
  fi
  ci_record "$name" "$rc" "$log" "$((SECONDS - t0))"
  if [ "$rc" = 0 ]; then pass+=("$name"); else fail+=("$name"); fi
}
# A FILE GIT TRACKS IS NOT OPTIONAL.  `maybe` turned ANY missing path into a
# SKIP, so deleting or renaming `tools/docs_check.py`, `harness/sv/diff_test.py`
# or `harness/spice/*.py` left CI green — 34 of 39 steps went through it.  The
# discriminator is mechanical and needs no list: if the repository tracks the
# path, its absence is a DEFECT; if it does not (a simulator binary, a
# generated artifact, an out-of-tree corpus), its absence is an environment
# fact and SKIP is honest.
maybe() { # maybe <name> <required-file> <command...>
  local name="$1" req="$2"; shift 2
  ci_wants "$name" || return 0
  if [ -e "$req" ]; then step "$name" "$@"; return; fi
  if git ls-files --error-unmatch -- "$req" >/dev/null 2>&1; then
    echo "=== [$name] FAIL — $req is TRACKED by this repository and is missing."
    echo "    A gate file that vanished is a defect, not an absent simulator."
    fail+=("$name")
    ci_note "$name" fail "$req is tracked by this repository and is missing"
  else
    echo "=== [$name] SKIP ($req not present, and not tracked — an environment fact)"
    skip+=("$name")
    ci_note "$name" skip "$req not present, and not tracked"
  fi
}

cpp_extractor_step() {
  local frontend="${LEANCPP_CLANG:-clang++}"
  case "${CI_FILTER:- cpp-extractor-tests }" in *" cpp-extractor-tests "*) ;; *) return 0 ;; esac
  if command -v "$frontend" >/dev/null 2>&1; then
    step "cpp-extractor-tests" env LEANCPP_TEST_LEAN=1 python3 extractors/cpp/test_extract.py
  else
    echo "=== [cpp-extractor-tests] SKIP ($frontend not found)"
    skip+=("cpp-extractor-tests")
  fi
}

cpp_structured_binding_wall_step() {
  ci_wants "cpp-structured-binding-wall-tests" || return 0
  if [ -n "${LEAN_C_CLANGXX:-}" ] &&
     [ -n "${LEAN_C_STRING_BYTES_PLUGIN:-}" ] &&
     [ -n "${LEAN_C_FLOATING_BITS_PLUGIN:-}" ] &&
     [ -n "${LEAN_C_RECORD_LAYOUT_PLUGIN:-}" ] &&
     [ -n "${LEAN_C_STRUCTURED_TYPE_PLUGIN:-}" ]; then
    step "cpp-structured-binding-wall-tests" \
      python3 harness/cpp_structured_binding_wall_test.py
  else
    echo "=== [cpp-structured-binding-wall-tests] SKIP (pinned C++ frontend/plugins are not configured)"
    skip+=("cpp-structured-binding-wall-tests")
    ci_note "cpp-structured-binding-wall-tests" skip "pinned C++ frontend/plugins are not configured"
  fi
}

c_s3_cleanroom_step() {
  ci_wants "c-s3-cleanroom-tests" || return 0
  if [ -n "${LEAN_C_CLANG:-}" ]; then
    step "c-s3-cleanroom-tests" python3 harness/c_s3_cleanroom_test.py
  else
    echo "=== [c-s3-cleanroom-tests] SKIP (pinned C frontend is not configured)"
    skip+=("c-s3-cleanroom-tests")
    ci_note "c-s3-cleanroom-tests" skip "pinned C frontend is not configured"
  fi
}

c_differential_step() {
  ci_wants "c-differential-tests" || return 0
  if [ -n "${LEAN_C_CLANG:-}" ] && [ -n "${LEAN_C_STRUCTURED_TYPE_PLUGIN:-}" ]; then
    step "c-differential-tests" python3 harness/c_diff_test.py
  else
    echo "=== [c-differential-tests] SKIP (pinned C toolchain is not configured)"
    skip+=("c-differential-tests")
    ci_note "c-differential-tests" skip "pinned C toolchain is not configured"
  fi
}

c_audit8_differential_step() {
  ci_wants "c-audit8-differential-tests" || return 0
  if [ -n "${LEAN_C_CLANG:-}" ] && [ -n "${LEAN_C_STRUCTURED_TYPE_PLUGIN:-}" ]; then
    step "c-audit8-differential-tests" python3 harness/c_diff_test.py \
      --cases harness/c_audit8_battery.json \
      --audit-baseline harness/c_audit8_battery_baseline.json \
      --allow-oracle
  else
    echo "=== [c-audit8-differential-tests] SKIP (pinned C toolchain is not configured)"
    skip+=("c-audit8-differential-tests")
    ci_note "c-audit8-differential-tests" skip "pinned C toolchain is not configured"
  fi
}

# THE TOOLS' OWN REFUSAL PATHS.  None of them ran in CI, so a gate could rot
# silently between audits — which is how four of this lane's tools shipped with
# defects the 2026-08-23 audit had to find by reading.
selftest_report() {
  local name="$1" output status elapsed t0="$SECONDS"
  shift
  output="$(mktemp "${TMPDIR:-/tmp}/ci-selftest-output.XXXXXX")" || return 1
  if "$@" >"$output" 2>&1; then
    elapsed=$((SECONDS - t0))
    if [ "${CI_SELFTEST_TIMING:-0}" = 1 ]; then
      echo "    SELF-TEST PASS: $name (${elapsed}s)"
    fi
    rm -f "$output"
    return 0
  else
    status=$?
  fi
  elapsed=$((SECONDS - t0))
  if [ "${CI_SELFTEST_TIMING:-0}" = 1 ]; then
    echo "    SELF-TEST FAILED: $name (exit $status, ${elapsed}s)"
  else
    echo "    SELF-TEST FAILED: $name (exit $status)"
  fi
  cat "$output"
  rm -f "$output"
  return 1
}

selftests() {
  local t rc=0 stub saved_timing="${CI_SELFTEST_TIMING:-}"
  # A no-op `lake` in front of PATH, plus the sentinel every descendant
  # inherits.  Belt (argv), suspenders (sentinel), and a stub so that even a
  # successful re-entry cannot reach a real build.
  stub="$(mktemp -d "${TMPDIR:-/tmp}/ci-selftest-stub.XXXXXX")" || return 1
  # `lean` JOINS `lake` ON THE NAME ROUTE.  Both are on PATH via elan, and a
  # stub covering one of them is a guard with a spelling in it.
  for b in lake lean; do
    cat > "$stub/$b" <<STUB
#!/usr/bin/env bash
echo "$b: REFUSED — a self-test may not invoke $b (no ticket, A11)." >&2
exit 97
STUB
    chmod +x "$stub/$b"
  done
  # AND THE OTHER ROUTE: WITHHOLD THE BUILD PRODUCTS (2026-08-26, qol-80).
  # A stub on PATH stops Lean reached BY NAME.  It does not stop Lean reached
  # BY ABSOLUTE PATH, and this repo's own runner is reached that way:
  # `tools/leanpy` runs REPO_ROOT/.lake/build/bin/leanmodels-run directly and
  # falls back to `lake` only when that file is ABSENT.  On a COLD clone the
  # stub catches the fallback and looks sufficient; on a WARM clone — every
  # working lane's — the binary is there and the stub is stepped around.  That
  # is the exact route the A11 breach of 2026-08-23 took.
  #
  # So the children run inside a symlink view of this tree with `.lake`
  # WITHHELD, which turns the absolute-path route back into the fallback the
  # stub can see.  A guard on the name covers one of the two routes; only
  # withholding the products covers the other.
  view="$(mktemp -d "${TMPDIR:-/tmp}/ci-selftest-view.XXXXXX")" || return 1
  for e in $(ls -A .); do
    [ "$e" = ".lake" ] && continue
    ln -s "$PWD/$e" "$view/$e" 2>/dev/null || true
  done
  # DELIBERATELY NOT PINNING GIT_DIR/GIT_WORK_TREE, which is the opposite of
  # what triad.sh's attested gates do, and the asymmetry is measured rather
  # than assumed.  These children `git init` their OWN fixture repos, and an
  # exported GIT_DIR would hijack every one of them; triad's gates instead
  # INSPECT the clone, where an unpinned git inside a view of symlinks calls
  # every tracked file a typechange.  Measured: the tool self-tests are 452
  # ok, 0 failed run from inside the view with no pin.
  #
  # RESTORED ON THE WAY OUT (2026-12).  `step` runs this function in ci.sh's
  # own shell, so the sentinel and the stub PATH used to stay exported for
  # every LATER phase of the run.  They are put back before returning.
  local saved_path="$PATH"
  export LS_CI_SELF_TEST=1
  # Keep a duration line for every tool in the phase artifact.  The opt-in
  # switch preserves the quiet helper contract used by tools/test_ci_selftests.py.
  export CI_SELFTEST_TIMING=1
  export PATH="$stub:$PATH"
  for t in tools/*.sh; do
    [ -r "$t" ] || continue
    # A CASE ARM, not the STRING.  Matching the bare string picked up `ci.sh`
    # ITSELF — which mentions --self-test in this very function — so the loop
    # re-entered CI and started an UNTICKETED `lake build`.  A tool that merely
    # talks about the flag does not accept it.
    # Both handler spellings in this tree — a `case` arm and an equality test —
    # and neither matches `ci.sh`, which only MENTIONS the flag.
    grep -qE -- '--self-test\)|= "--self-test"' "$t" || continue
    case "$t" in */ci.sh) continue ;; esac        # belt: never re-enter CI
    # A per-tool timeout, so a future tool that hangs cannot hang CI.
    if ! ( cd "$view" && selftest_report "${t##*/}" timeout 240 bash "$t" --self-test ); then
      rc=1
    fi
  done
  ( cd "$view" && selftest_report docs_check.py python3 tools/docs_check.py --self-test ) || rc=1
  ( cd "$view" && selftest_report check_private_names.py python3 tools/check_private_names.py --self-test ) || rc=1
  # The comment-form gate's own regression set, run where the other tools'
  # are: a fixture nobody runs is not a fixture.
  ( cd "$view" && selftest_report lean_comment_forms.py python3 harness/lean_comment_forms.py --self-test ) || rc=1
  # THE HARNESS'S OWN ROWS, not any tier's corpus.  envelope_fresh is
  # LANE-ADDED per the floor law (the corpora are per-tier), so CI gates the
  # TOOL -- including its refusal path -- while adoption stays each lane's.
  ( cd "$view" && selftest_report envelope_fresh.py python3 harness/envelope_fresh.py --self-test ) || rc=1
  # The Python lane's 12 GiB swap-disabled gate must at least verify that its
  # user systemd scope is available on this host before a measured module run.
  ( cd "$view" && selftest_report lean_memory_gate.py python3 tools/lean_memory_gate.py --self-test ) || rc=1
  # The C lane's offline floor is shared CI infrastructure. Keep these exact
  # command forms here so the corpus pin, scorer, survey schema, and leanc
  # wrapper cannot silently lose their refusal-path coverage.
  ( cd "$view" && selftest_report c_corpus_fetch.py python3 tools/c_corpus_fetch.py --selftest ) || rc=1
  ( cd "$view" && selftest_report c_torture_score.py python3 harness/c_torture_score.py --selftest ) || rc=1
  ( cd "$view" && selftest_report c_survey_selftest.py python3 harness/c_survey.py --self-test ) || rc=1
  ( cd "$view" && selftest_report c_survey_check.py python3 harness/c_survey.py --check ) || rc=1
  ( cd "$view" && selftest_report leanc.py python3 tools/leanc --self-test ) || rc=1
  rm -rf "$stub" "$view"
  PATH="$saved_path"; export PATH
  unset LS_CI_SELF_TEST
  if [ -n "$saved_timing" ]; then
    export CI_SELFTEST_TIMING="$saved_timing"
  else
    unset CI_SELFTEST_TIMING
  fi
  return "$rc"
}

# THE BUILD IS GATED BY HOST.  On a GitHub runner the build IS the point; on
# any other machine a bare `lake` is an unticketed Lean invocation (A11) in
# whatever clone happens to be cwd — which is how 26 recursive ci.sh instances
# each started one.  There is NO local override that reaches bare lake: a local
# caller who wants a build takes a ticket, full stop.  `--require-build` only
# turns the skip into a FAILURE, for a caller that must not proceed without it.
# THE TARGETS lake-build BUILDS, one Lake process per line: "<lane>\t<target>...".
# Lake's bare build keeps the complete default-target graph and its
# completed-job state in one process.  On the hosted runner that retained
# state grows until the final Python targets receive SIGTERM, even with a
# single Lean elaboration worker.  So each library root and executable gets a
# fresh Lake process, each language group of Examples one more, and Python --
# which has enough proof targets to exhaust the runner even after the split --
# one per source file.  `--list-targets` prints the same list (a lane's
# pre-push builds from it), filtered by lane and by --changed-from.
lake_target_groups() {
  python3 tools/ci_target_groups.py
}

# THE SV SMOKE SET (tools/sv_smoke_targets.txt): built FIRST by the long job, in
# minutes, so a broken toolchain or core library is known before the hours-long
# lake-build; and always part of an SV pre-push's targets (--list-targets).
sv_smoke_targets() {
  [ -r tools/sv_smoke_targets.txt ] || return 0
  sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_smoke_targets.txt
}

# The smoke set catches the shared evaluator, but it does not necessarily
# import a changed library module.  On a push, compile each changed
# LeanModels module and every direct LeanModels importer that is not already
# known red.  This is deliberately derived from the same changed-file query
# used by --list-targets, so a changed module cannot pass merely because the
# smoke cache happened to contain an old .olean.
library_importers() {
  local module="$1" escaped
  escaped="${module//./\\.}"
  git grep -l -E "^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?${escaped}([[:space:]]|$)" -- '*.lean' 2>/dev/null || true
}
changed_library_targets() {
  [ -n "$CHANGED_FROM" ] || return 0
  local changed path module importer dep known
  changed="$(python3 tools/ci_known_red.py changed --base "$CHANGED_FROM" --worktree)" || return 2
  declare -A selected=()
  while IFS= read -r path; do
    case "$path" in
      LeanModels.lean) module=LeanModels ;;
      LeanModels/*.lean) module="${path%.lean}"; module="${module//\//.}" ;;
      *) continue ;;
    esac
    selected["$module"]=1
  done <<< "$changed"
  for module in "${!selected[@]}"; do
    while IFS= read -r importer; do
      [ -n "$importer" ] || continue
      dep="${importer%.lean}"; dep="${dep//\//.}"
      dep="${dep/Examples.system-verilog/Examples.«system-verilog»}"
      [ "$dep" = "$module" ] && continue
      known="${importer}"
      if awk -F '\t' -v item="$known" '$1 == "lake-build" && $2 == item { found=1 } END { exit !found }' tools/ci_known_red.tsv; then
        continue
      fi
      selected["$dep"]=1
    done < <(library_importers "$module")
  done
  printf '%s\n' "${!selected[@]}" | sort
}
lake_smoke_step() {
  ci_wants lean-smoke-build || return 0
  if [ "${GITHUB_ACTIONS:-}" != "true" ]; then
    echo "=== [lean-smoke-build] SKIPPED on non-CI host — Lean builds go through tools/triad.sh (A11)"
    if [ "$REQUIRE_BUILD" = "1" ]; then fail+=("lean-smoke-build"); else skip+=("lean-smoke-build"); fi
    return
  fi
  local rc=0 log t0="$SECONDS" targets=() changed_targets=() target target_path target_rc
  mapfile -t targets < <(sv_smoke_targets)
  if [ -n "$CHANGED_FROM" ]; then
    local changed_target_text
    if changed_target_text="$(changed_library_targets)"; then
      if [ -n "$changed_target_text" ]; then
        mapfile -t changed_targets <<< "$changed_target_text"
        # The scheduled library/example build is the complete importer check.
        # A push smoke must stay within the hosted runner's short window, so it
        # rebuilds the changed library modules here and lets the smoke set below
        # exercise them through representative importers.  Running one fresh
        # Lake process per importer made a three-module SV change expand to more
        # than 300 serial builds and the hosted runner terminated the job before
        # it could publish any phase result.
        local -a changed_modules=()
        local target
        for target in "${changed_targets[@]}"; do
          case "$target" in
            LeanModels|LeanModels.*) changed_modules+=("$target") ;;
          esac
        done
        changed_targets=("${changed_modules[@]}")
      fi
    else
      echo "error: LeanModels changed-target selection failed" >&2
      rc=1
    fi
  fi
  log="${CI_RESULTS:-${TMPDIR:-/tmp}}/lean-smoke-build.log"
  [ -n "$CI_RESULTS" ] || log="$(mktemp "${TMPDIR:-/tmp}/lean-smoke-build.XXXXXX")"
  echo "=== [lean-smoke-build] lake build ${#targets[@]} smoke targets and ${#changed_targets[@]} changed library targets (quiet; errors only)"
  : > "$log"
  # Build changed modules one at a time so a timeout names the exact module
  # that was not built, while later dependants still get an attempt.
  for target in "${changed_targets[@]}"; do
    target_path="${target//./\/}.lean"
    echo "lake build $target" >> "$log"
    target_rc=0
    timeout --foreground "${CI_CHANGED_LEAN_TIMEOUT:-900}" \
      lake -q --log-level=error build "$target" >> "$log" 2>&1 || target_rc=$?
    if [ "$target_rc" = 124 ]; then
      echo "error: $target_path:0:0: NOT BUILT (changed-module timeout)" >> "$log"
      rc=1
    elif [ "$target_rc" != 0 ]; then
      echo "error: $target_path:0:0: changed-module build failed" >> "$log"
      rc=1
    fi
  done
  if [ "${#targets[@]}" -gt 0 ]; then
    echo "lake build ${targets[*]}" >> "$log"
    lake -q --log-level=error build "${targets[@]}" >> "$log" 2>&1 || rc=1
  fi
  if [ -n "$CI_RESULTS" ]; then
    ci_record lean-smoke-build "$rc" "$log" "$((SECONDS - t0))"
  else
    cat "$log"
  fi
  if [ "$rc" = 0 ]; then pass+=("lean-smoke-build"); else fail+=("lean-smoke-build"); fi
}

lake_build_step() {
  ci_wants lake-build || return 0
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    local build_failed=0 lane line runner_built=0
    local log="${CI_RESULTS:-${TMPDIR:-/tmp}}/lake-build.log" t0="$SECONDS"
    [ -n "$CI_RESULTS" ] || log="$(mktemp "${TMPDIR:-/tmp}/lake-build.XXXXXX")"
    : > "$log"
    echo "=== [lake-build] one Lake process per target group (quiet; errors only)"
    # QUIET BY DEFAULT.  Each per-file Python build replayed ~17,000 lines of
    # its dependencies' messages, which made the job log 236 MB.  Errors are
    # still printed; warnings and progress are not.
    while IFS=$'\t' read -r lane line; do
      read -r -a targets <<< "$line"
      echo "lake build ${targets[*]}" >> "$log"
      if lake -q --log-level=error build "${targets[@]}" >> "$log" 2>&1; then
        [ "${targets[*]}" = leanmodels-run ] && runner_built=1
      else
        echo "LAKE-GROUP-FAILED $lane ${targets[*]:0:3}" >> "$log"
        build_failed=1
      fi
    done < <(lake_target_groups)
    # THE RUNNER'S SOURCE STAMP, written where it is sound: Lake has just said
    # the binary is current.  The cache restores an old binary next to a fresh
    # checkout, so without this the Python harnesses refused it whenever any
    # Lean file anywhere had changed (tools/leanpy, "no trustworthy source stamp").
    if [ "$runner_built" = 1 ]; then
      python3 tools/leanpy --stamp-after-build >> "$log" 2>&1 || build_failed=1
    fi
    # A KNOWN-RED MODULE THAT LAKE DID NOT REPORT was either built or never
    # attempted (an import failed first).  Only Lake can tell which, so each
    # one is probed: up to date is a measured green; anything else decides nothing.
    if [ "$build_failed" = 1 ] && [ -r tools/ci_known_red.tsv ]; then
      while IFS= read -r target; do
        grep '^error: ' "$log" | grep -qF "$target:" && continue
        if lake -q build --no-build "$target" >/dev/null 2>&1; then
          echo "PROBE-GREEN $target" >> "$log"
        else
          echo "PROBE-UNBUILT $target" >> "$log"
        fi
      done < <(awk -F'\t' '$1 == "lake-build" && $2 ~ /\.lean$/ { print $2 }' tools/ci_known_red.tsv)
    fi
    if [ -n "$CI_RESULTS" ]; then
      ci_record lake-build "$build_failed" "$log" "$((SECONDS - t0))"
    else
      cat "$log"
    fi
    if [ "$build_failed" = 0 ]; then pass+=("lake-build"); else fail+=("lake-build"); fi
    return
  fi
  echo "=== [lake-build] SKIPPED on non-CI host — Lean builds go through tools/triad.sh (A11)"
  if [ "$REQUIRE_BUILD" = "1" ]; then
    echo "    --require-build was passed, so a skipped build is a FAILURE here."
    fail+=("lake-build")
  else
    skip+=("lake-build")
  fi
}

# THE SAME GATE FOR `lake env lean`.  A11 makes no exception for it — "any
# Lean process is Lean execution" — and two spice steps ran it directly.  The
# ruling was written about `lake build`; this applies its reason rather than
# its letter, and is flagged as an extension rather than smuggled in.
maybe_lean() { # maybe_lean <name> <required-file> <command...>
  local name="$1"
  ci_wants "$name" || return 0
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then maybe "$@"; return; fi
  echo "=== [$name] SKIPPED on non-CI host — Lean builds go through tools/triad.sh (A11)"
  if [ "$REQUIRE_BUILD" = "1" ]; then fail+=("$name"); else skip+=("$name"); fi
}

sv_library_build() {
  local modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done < <(sed -e 's/#.*//' -e '/^[[:space:]]*$/d' tools/sv_library_build_modules.txt)
  [ "${#modules[@]}" -gt 0 ] || {
    echo "sv-library-build: no orphan modules listed" >&2
    return 2
  }
  echo "sv-library-build: building ${#modules[@]} orphan LeanModels.Sv modules"
  lake -q --log-level=error build "${modules[@]}"
}


# IS THE MARKDOWN STRUCTURALLY INTACT?  Master shipped conflict markers TWICE
# (47544f1 committed them into docs/backlog/qol.md; a1bb01e appended around
# them rather than resolving them), and nothing noticed: no content was lost,
# `docs_check` gates marked code blocks, `backlog-index.sh` gates index
# freshness, and `## ` headings parse fine on either side of a marker.  Nothing
# was pointed at the question this asks (§5.4b).  Both were mine.
#
# THE ONE FALSE POSITIVE IT CAN HAVE, named rather than discovered: a Markdown
# SETEXT underline of exactly seven `=` is legitimate and would trip this.  The
# tree has none — measured — and this repository writes `##`, so the fix if it
# ever fires that way is the heading, not the gate.
conflict_markers() {            # [dir] -> 1 when the TRACKED tree carries any
  local d="${1:-.}" hits
  hits="$(git -C "$d" grep -nE '^(<<<<<<<|>>>>>>>|=======$)' -- . 2>/dev/null || true)"
  [ -n "$hits" ] || return 0
  echo "    CONFLICT MARKERS in the tracked tree:"
  printf '%s\n' "$hits" | head -10 | sed 's/^/      /'
  echo "    A merge was committed unresolved.  Resolve and re-commit."
  return 1
}

# EVERY VALUE-TAKING FLAG, PROBED.  `tools/triad.sh --gates` written with no
# value SPUN FOREVER, silently, burning a core: `${2:-}` accepted the missing
# value, `shift 2` then failed with one argument left, and the `while [ $# ]`
# loop re-entered on the same argument.  No output, no lock taken, nothing to
# distinguish it from waiting in the build queue — it cost the Go lane 31
# minutes across two runs.  Eleven of this lane's tools had the identical arm.
#
# DISCOVERY, NOT A LIST.  The arms are found by READING the tools, so a new
# tool or a new flag is covered without anyone remembering that this gate
# exists — a list here would have to be maintained by the same attention that
# wrote the unguarded arm in the first place.
#
# The two assertions are the two failure modes, and neither is about wording:
# the probe must TERMINATE (not 124 — that is the spin) and must NOT SUCCEED
# (not 0 — that is the near-miss, where the run continues on a DEFAULT scope
# and reports green against less than the caller asked for).
argv_guards() { # [dir] -> 1 if any value-taking flag tolerates a missing value
  local dir="${1:-tools}" stub f fl out rc n=0 bad=0 named=0
  stub="$(mktemp -d "${TMPDIR:-/tmp}/ci-argv.XXXXXX")" || return 1
  cat > "$stub/lake" <<'STUB'
#!/usr/bin/env bash
echo "lake: REFUSED — an argv probe may not invoke lake (no ticket, A11)." >&2
exit 97
STUB
  chmod +x "$stub/lake"
  for f in "$dir"/*.sh; do
    [ -r "$f" ] || continue
    # READ THE WHOLE ARM, not the first line of it.  A `grep` for
    # `--flag).*shift 2` on ONE line missed `sites.sh --channel`, whose arm
    # spans two lines because its value is appended with a newline — the same
    # under-read that had `laws.sh --gate-set` anchored at column 0 and
    # reporting 16 gates where the file declares 44.  An arm runs to its `;;`.
    for fl in $(awk '
          # A FIXTURE IS NOT A TOOL.  Without this cut the probe discovered
          # `--flag` from the two fixture scripts heredoc-ed into THIS file
          # and then probed `ci.sh --flag`, which is not one of its arms.
          /VERIFY_GUARDS" = "1"/                { fixture = 1 }
          fixture && /verify-guards: \$vok ok/  { fixture = 0; next }
          fixture                               { next }
          /^[ \t]*--[a-z-]+\)/ { flag = $0
                                 sub(/^[ \t]*/, "", flag); sub(/\).*/, "", flag)
                                 buf = ""; in_arm = 1 }
          in_arm            { buf = buf " " $0 }
          in_arm && /;;/    { if (buf ~ /shift 2/) print flag; in_arm = 0 }
        ' "$f" | sort -u); do
      n=$((n + 1))
      # Bounded, because the defect under test is an INFINITE LOOP: an
      # unguarded tool would hang this gate instead of failing it.
      out="$(LS_CI_SELF_TEST=1 PATH="$stub:$PATH" timeout 10 bash "$f" "$fl" 2>&1)"
      rc=$?
      case "$rc" in
        124) echo "    SPINS: ${f##*/} $fl — a value flag written last never returns"; bad=$((bad+1)) ;;
        0)   echo "    ACCEPTS A MISSING VALUE: ${f##*/} $fl — it continued on a default"; bad=$((bad+1)) ;;
        *)   printf '%s' "$out" | grep -q 'needs a value' && named=$((named+1)) ;;
      esac
    done
  done
  rm -rf "$stub"
  echo "    $n value-taking flags probed, $named refused by name, $bad tolerant"
  [ "$bad" = "0" ]
}

# THE SV ROUND-TRIP GATE, WHICH WAS ORPHANED.  `laws.sh --gate-set` enumerated
# the declared gate sets and found `.sv` as a kind with 21 committed envelopes
# and ZERO mentions of harness/sv_round_trip.py in this file: the SV lane's own
# gate was never in CI.  It is host-safe — it re-runs extractors/sv/extract.py
# over Examples/system-verilog/**/*.sv.json inside a scratch mirror and compares
# bytes; no simulator, no network, no Lean — and it takes no argument, reading
# the envelope root from its own location.  So it is a full step.
#
# THE INTERPRETER IS PART OF THE GATE.  The extractor imports pyslang, which
# .github/workflows/ci.yml installs under python3.12 (falling back to python3)
# and which tools/lean_magic.py names for the same reason.  Measured before
# wiring: on a dev host without it, all 18 live envelopes come back
# `REFUSE extractor-failed: ModuleNotFoundError: No module named 'pyslang'` —
# a red reporting an ABSENT PACKAGE as though it were envelope drift, which is
# the one distinction this gate exists to make.  So the interpreter is CHOSEN
# BY CAPABILITY (which python can actually import pyslang?), never by name.
sv_python() { # -> prints an interpreter that can import pyslang; 1 if none can
  local py
  for py in python3.12 python3; do
    command -v "$py" >/dev/null 2>&1 || continue
    "$py" -c "import pyslang" >/dev/null 2>&1 || continue
    printf '%s\n' "$py"; return 0
  done
  return 1
}
# THE CHANGED-ONLY SCOPE OF AN ENVELOPE PHASE.  With --changed-from REV the
# envelope sweeps check only envelopes whose envelope file, recorded source or
# tier extractor changed since REV (a changed extractor selects the whole
# tier).  The selection is written to DIR/<phase>.scope, where the known-red
# judgement reads it: an envelope outside it was not measured.  Prints the
# extra arguments for the harness (none for a full sweep).
envelope_scope() { # envelope_scope <phase> <tier>
  # A scope left in a reused results directory must not narrow a full sweep.
  [ -z "$CI_RESULTS" ] || rm -f "$CI_RESULTS/$1.scope"
  [ -n "$CHANGED_FROM" ] || return 0
  ci_wants "$1" || return 0
  local list="${CI_RESULTS:-${TMPDIR:-/tmp}}/$1.scope"
  [ -n "$CI_RESULTS" ] || list="$(mktemp "${TMPDIR:-/tmp}/ci-scope.XXXXXX")"
  if ! python3 tools/ci_known_red.py scope --tier "$2" --base "$CHANGED_FROM" \
       --worktree > "$list"; then
    echo "ALL" > "$list"   # an unreadable diff falls back to the whole tier
  fi
  [ "$(cat "$list")" = ALL ] || printf '%s\n' --only "$list"
}

sv_round_trip_step() {
  local py scope=()
  ci_wants sv-extractor-tests sv-round-trip || return 0
  if py="$(sv_python)"; then
    step "sv-extractor-tests" "$py" -m unittest discover -s extractors/sv
    ci_wants sv-round-trip && mapfile -t scope < <(envelope_scope sv-round-trip sv)
    step "sv-round-trip" "$py" harness/sv_round_trip.py ${scope[@]+"${scope[@]}"}
    return
  fi
  # pyslang is NOT tracked by this repository, so its absence is an environment
  # fact and SKIP is honest — the same discriminator `maybe` applies to an
  # absent simulator.  On a GitHub runner it is not: the workflow installs it
  # there, so a runner that cannot import it has a broken install, and skipping
  # would retire the gate exactly where it is the only reader.
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    echo "=== [sv-round-trip] FAIL — no python3.12/python3 can import pyslang,"
    echo "    but .github/workflows/ci.yml installs it on this runner.  A gate"
    echo "    that cannot run in CI is not a skip, it is a broken install."
    fail+=("sv-extractor-tests" "sv-round-trip")
  else
    echo "=== [sv-round-trip] SKIP (no python3.12/python3 can import pyslang —"
    echo "    an environment fact, not envelope drift; pyslang is not tracked)"
    # UNPINNED (2026-08-26), with the workflow. extract.py stamps the FAMILY
    # ("pyslang-11"), not the version, so a point release changes no committed
    # byte -- and sv_round_trip now resolves the pinned frontend before it
    # compares, refusing by name on a wrong family instead of handing anyone
    # 18 DIVERGEs and the impression that the envelopes drifted.
    echo "    To run it here: python3.12 -m pip install 'pyslang~=11.0'"
    skip+=("sv-extractor-tests" "sv-round-trip")
  fi
}

# FRESHNESS is a different question from ROUND-TRIP, and both are needed.
# sv_round_trip asks "does the committed envelope regenerate byte-identically";
# envelope_fresh asks "does it regenerate AT ALL from the source in this tree",
# ignoring the frontend stamp. An envelope can round-trip and still be stale
# against an edited source, which is the pipeline stage nobody re-runs.
#
# Baseline at wiring (measured 2026-08-26, pyslang 11.0.0): FRESH 18, NOT-LIVE 3.
# The three not-live are sourceless (alu_div, ff_one, popcnt) and cannot become
# fresh here. ANY STALE row is now a real finding, not harness noise.
sv_envelope_fresh_step() {
  local py scope=() workers raw_workers
  ci_wants sv-envelope-fresh || return 0
  if py="$(sv_python)"; then
    mapfile -t scope < <(envelope_scope sv-envelope-fresh sv)
    # SV_ENVELOPE_WORKERS is the phase-specific throttle.  LEAN_NUM_THREADS
    # remains a compatible lower-level override for runners that already use
    # that convention to cap parallel work.
    raw_workers="${SV_ENVELOPE_WORKERS:-${LEAN_NUM_THREADS:-}}"
    if [ -z "$raw_workers" ]; then
      raw_workers="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)"
    fi
    case "$raw_workers" in
      ''|*[!0-9]*) echo "=== [sv-envelope-fresh] FAIL — SV_ENVELOPE_WORKERS must be a positive integer"; fail+=("sv-envelope-fresh"); return 0 ;;
    esac
    workers="$raw_workers"
    [ "$workers" -gt 8 ] && workers=8
    [ "$workers" -lt 1 ] && { echo "=== [sv-envelope-fresh] FAIL — SV_ENVELOPE_WORKERS must be positive"; fail+=("sv-envelope-fresh"); return 0; }
    step "sv-envelope-fresh" "$py" harness/envelope_fresh.py --tier sv --workers "$workers" ${scope[@]+"${scope[@]}"}
    return
  fi
  # Same discriminator as sv-round-trip, for the same reason: pyslang is not
  # tracked here, so its absence is an environment fact off a runner -- and a
  # BROKEN INSTALL on one, where the workflow installs it.
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    echo "=== [sv-envelope-fresh] FAIL — no python3.12/python3 can import pyslang,"
    echo "    but .github/workflows/ci.yml installs it on this runner.  A gate"
    echo "    that cannot run in CI is not a skip, it is a broken install."
    fail+=("sv-envelope-fresh")
  else
    echo "=== [sv-envelope-fresh] SKIP (no python3.12/python3 can import pyslang —"
    echo "    an environment fact, not envelope staleness; pyslang is not tracked)"
    echo "    To run it here: python3.12 -m pip install 'pyslang~=11.0'"
    skip+=("sv-envelope-fresh")
  fi
}

# THE GUARDS, VERIFIED — placed after the definitions so it drives the REAL
# `lake_build_step` rather than a copy of it, and before any step runs.
if [ "$VERIFY_GUARDS" = "1" ]; then
  vok=0; vbad=0
  vcheck() { if [ "$2" = "$3" ]; then vok=$((vok+1)); echo "  ok   $1"; \
             else vbad=$((vbad+1)); echo "  FAIL $1: got '$2' want '$3'"; fi; }

  # The changed-library selector must see direct importers outside LeanModels.
  # This is a live git-grep check against the representative importer that was
  # omitted by the old LeanModels-only pathspec.
  importer_probe="$(library_importers LeanModels.Sv.Param | grep -Fx 'Examples/system-verilog/clog2/proof.lean' || true)"
  vcheck "changed importer search includes Examples" "$importer_probe" \
         "Examples/system-verilog/clog2/proof.lean"

  out="$(bash "$0" --self-test 2>&1)"; rc=$?
  vcheck "an unknown flag REFUSES, never runs CI"  "$rc" "2"
  vcheck "  ...naming what it got"                 "$(printf '%s' "$out" | grep -c -- 'got: --self-test')" "1"
  out="$(LS_CI_SELF_TEST=1 bash "$0" 2>&1)"; rc=$?
  vcheck "the sentinel REFUSES re-entry"           "$rc" "2"
  vcheck "  ...naming A11"                         "$(printf '%s' "$out" | grep -c 'A11')" "1"

  # A stub that RECORDS being called, so "no lake was invoked" is an assertion
  # rather than a hope.
  vstub="$(mktemp -d "${TMPDIR:-/tmp}/ci-vg.XXXXXX")"
  cat > "$vstub/lake" <<VSTUB
#!/usr/bin/env bash
touch "$vstub/INVOKED"
exit 97
VSTUB
  chmod +x "$vstub/lake"
  vpath="$PATH"; PATH="$vstub:$PATH"

  # CALLED DIRECTLY, output to a FILE: `$( … )` is a subshell, so the array
  # mutations the step records would be discarded — which is exactly what the
  # first cut measured, reading empty arrays as a failing gate.
  vout="$vstub/out"
  rm -f "$vstub/INVOKED"; pass=(); fail=(); skip=()
  GITHUB_ACTIONS= lake_build_step > "$vout" 2>&1
  out="$(cat "$vout")"
  vcheck "off a CI host the build is SKIPPED"      "$(printf '%s' "$out" | grep -c 'SKIPPED on non-CI host')" "1"
  vcheck "  ...naming triad.sh and A11"            "$(printf '%s' "$out" | grep -c 'tools/triad.sh (A11)')" "1"
  vcheck "  ...and NO lake was invoked"            "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "none"
  vcheck "  ...recorded as a skip, not a pass"     "${skip[*]}" "lake-build"

  rm -f "$vstub/INVOKED"; pass=(); fail=(); skip=()
  REQUIRE_BUILD=1 GITHUB_ACTIONS= lake_build_step > "$vout" 2>&1
  vcheck "--require-build turns the skip into a FAIL" "${fail[*]}" "lake-build"
  vcheck "  ...and STILL invokes no lake"          "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "none"

  rm -f "$vstub/INVOKED"; pass=(); fail=(); skip=()
  GITHUB_ACTIONS=true lake_build_step > "$vout" 2>&1
  vcheck "on a GitHub runner the step RUNS"        "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "called"
  vcheck "  ...and a stubbed lake fails it"        "${fail[*]}" "lake-build"

  rm -f "$vstub/INVOKED"; pass=(); fail=(); skip=()
  GITHUB_ACTIONS= maybe_lean "probe" /etc/hosts lake env lean --run /dev/null > "$vout" 2>&1
  vcheck "lake env lean is gated the same way"    "$(grep -c 'SKIPPED on non-CI host' "$vout")" "1"
  vcheck "  ...and invokes no lake either"        "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "none"

  # ---- THE ABSOLUTE-PATH ROUTE, WHICH IS THE ONE THE A11 BREACH TOOK.
  # A WARM fake clone, because warm is the only interesting case: on a COLD
  # clone the binary is absent, the fallback fires, the stub catches it, and
  # layer 3 looks sufficient while covering only one of the two routes.
  vwarm="$vstub/warm"; mkdir -p "$vwarm/.lake/build/bin" "$vwarm/tools"
  printf '#!/bin/sh\ntouch "%s/RAN-THE-BINARY"\n' "$vstub" > "$vwarm/.lake/build/bin/leanmodels-run"
  chmod +x "$vwarm/.lake/build/bin/leanmodels-run"
  # leanpy's ACTUAL shape: root from the script's own path without resolving
  # symlinks, the built binary by ABSOLUTE PATH, `lake` only as the fallback.
  printf '%s\n' '#!/bin/sh' \
    'R="$(cd "$(dirname "$0")/.." && pwd)"' \
    'if [ -x "$R/.lake/build/bin/leanmodels-run" ]; then exec "$R/.lake/build/bin/leanmodels-run"; fi' \
    'exec lake build' > "$vwarm/tools/leanpy"
  chmod +x "$vwarm/tools/leanpy"

  # (1) THE GUARD AS IT STOOD.  The stub is on PATH and the sentinel is set,
  # and neither is consulted, because nothing here is reached by name.
  rm -f "$vstub/INVOKED" "$vstub/RAN-THE-BINARY"
  ( cd "$vwarm" && LS_CI_SELF_TEST=1 sh tools/leanpy ) >/dev/null 2>&1
  vcheck "warm clone: the stub ALONE never sees it" "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "none"
  vcheck "  ...and Lean RAN — the breach route"     "$( [ -e "$vstub/RAN-THE-BINARY" ] && echo ran || echo no )" "ran"

  # (2) THE SAME CALL FROM A .lake-LESS VIEW.  The product is withheld, so the
  # absolute path misses, the fallback fires, and the stub that was always
  # there finally has something to catch.
  vview="$vstub/view"; mkdir -p "$vview"
  for e in $(ls -A "$vwarm"); do
    [ "$e" = ".lake" ] && continue
    ln -s "$vwarm/$e" "$vview/$e" 2>/dev/null || true
  done
  rm -f "$vstub/INVOKED" "$vstub/RAN-THE-BINARY"
  ( cd "$vview" && LS_CI_SELF_TEST=1 sh tools/leanpy ) >/dev/null 2>&1; rc=$?
  vcheck "  ...from the VIEW it never reaches Lean" "$( [ -e "$vstub/RAN-THE-BINARY" ] && echo ran || echo no )" "no"
  vcheck "  ...the stub catches the fallback"       "$( [ -e "$vstub/INVOKED" ] && echo called || echo none )" "called"
  vcheck "  ...and it dies LOUDLY, not quietly"     "$rc" "97"

  # The marker gate, both directions, against a real tracked file.
  vrepo="$vstub/repo"; mkdir -p "$vrepo"; git init -q "$vrepo" 2>/dev/null
  git -C "$vrepo" config user.email v@e; git -C "$vrepo" config user.name v
  printf '# clean\n' > "$vrepo/a.md"; git -C "$vrepo" add -A
  git -C "$vrepo" commit -qm base
  conflict_markers "$vrepo" > "$vout" 2>&1
  vcheck "a clean tree passes the marker gate"    "$?" "0"
  printf '<<<<<<< HEAD\nx\n=======\ny\n>>>>>>> other\n' > "$vrepo/a.md"
  git -C "$vrepo" add -A
  conflict_markers "$vrepo" > "$vout" 2>&1
  vcheck "a committed marker FAILS the gate"      "$?" "1"
  vcheck "  ...and names the file and line"       "$(grep -c 'a.md:1' "$vout")" "1"

  # THE ARGV GATE, BOTH DIRECTIONS, ON FIXTURES.  Run against the real tools
  # it would take minutes; run against two three-line scripts it measures the
  # same two things, and the SPIN direction can be exercised for real —
  # bounded by the gate's own timeout, which is itself the thing under test.
  va="$vstub/argv"; mkdir -p "$va"
  cat > "$va/guarded.sh" <<'GUARD'
#!/usr/bin/env bash
set -u
while [ $# -gt 0 ]; do
  case "$1" in
    --flag) [ "$#" -ge 2 ] || { echo "guarded.sh: flag $1 needs a value" >&2; exit 2; }
            V="$2"; shift 2 ;;
    *) shift ;;
  esac
done
GUARD
  cat > "$va/spinner.sh" <<'SPIN'
#!/usr/bin/env bash
set -u
while [ $# -gt 0 ]; do
  case "$1" in
    --flag) V="${2:-}"; shift 2 ;;
    *) shift ;;
  esac
done
SPIN
  chmod +x "$va/guarded.sh" "$va/spinner.sh"
  argv_guards "$va" > "$vout" 2>&1
  vcheck "the argv gate FAILS on a spinner"      "$?" "1"
  vcheck "  ...naming the tool and the flag"     "$(grep -c 'SPINS: spinner.sh --flag' "$vout")" "1"
  vcheck "  ...and it TERMINATED rather than hanging" "$(grep -c 'flags probed' "$vout")" "1"
  rm -f "$va/spinner.sh"
  argv_guards "$va" > "$vout" 2>&1
  vcheck "a guarded flag PASSES the same gate"   "$?" "0"
  vcheck "  ...counted as refused BY NAME"       "$(grep -c '1 refused by name, 0 tolerant' "$vout")" "1"
  # The discovery half: a flag nobody listed anywhere is still probed.
  vcheck "arms are DISCOVERED, not listed"       "$(grep -c '1 value-taking flags probed' "$vout")" "1"

  # THE SV GATE'S INTERPRETER CHOICE, BOTH WAYS.  Stubbed rather than probed,
  # so the rows read the same on a host that has pyslang and on one that does
  # not — the failure this guards against is a gate that reports a missing
  # package as envelope drift, and that must be reproducible either way.
  mkdir -p "$vstub/svok" "$vstub/svno"
  # `$1` is escaped: the heredoc is UNQUOTED so that $vstub expands, which
  # means every other dollar has to be spelled for the stub, not for here.
  cat > "$vstub/svok/python3.12" <<SVOK
#!/usr/bin/env bash
[ "\$1" = "-c" ] && exit 0      # this interpreter CAN import pyslang
touch "$vstub/SVRAN"            # ...and records that the harness was reached
exit 0
SVOK
  cat > "$vstub/svno/python3.12" <<SVNO
#!/usr/bin/env bash
[ "\$1" = "-c" ] && exit 1      # this interpreter CANNOT import pyslang
touch "$vstub/SVRAN"
exit 0
SVNO
  cp "$vstub/svno/python3.12" "$vstub/svno/python3"
  chmod +x "$vstub/svok/python3.12" "$vstub/svno/python3.12" "$vstub/svno/python3"

  # PATH set around the call rather than as a `VAR=v func` prefix, and the
  # command hash dropped with it: bash resolves an already-hashed `python3`
  # from the hash table, which would reach the real one past the stub.
  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  PATH="$vstub/svok:$vpath"; hash -r
  sv_round_trip_step > "$vout" 2>&1
  vcheck "a python that imports pyslang RUNS the gate" "$( [ -e "$vstub/SVRAN" ] && echo ran || echo none )" "ran"
  vcheck "  ...and both extractor gates pass"      "${pass[*]}" "sv-extractor-tests sv-round-trip"

  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  PATH="$vstub/svno:$vpath"; hash -r
  GITHUB_ACTIONS= sv_round_trip_step > "$vout" 2>&1
  vcheck "no pyslang off a CI host names both SKIPs" "${skip[*]}" "sv-extractor-tests sv-round-trip"
  vcheck "  ...naming the package, not drift"      "$(grep -c 'not envelope drift; pyslang' "$vout")" "1"
  vcheck "  ...and the harness never ran"          "$( [ -e "$vstub/SVRAN" ] && echo ran || echo none )" "none"

  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  GITHUB_ACTIONS=true sv_round_trip_step > "$vout" 2>&1
  vcheck "no pyslang ON a runner names both FAILs" "${fail[*]}" "sv-extractor-tests sv-round-trip"
  vcheck "  ...naming the workflow that installs it" "$(grep -c 'workflows/ci.yml installs it' "$vout")" "1"

  # A TRACKED FILE IS NOT OPTIONAL: the gate is called unconditionally, and no
  # future edit may downgrade it to a `maybe`.
  vcheck "the gate is called as a full step"       "$(grep -c '^sv_round_trip_step$' "$0")" "1"
  vcheck "  ...and never as a maybe"               "$(grep -cE '^maybe(_lean)? .*sv-round-trip' "$0")" "0"

  # THE FRESHNESS GATE GETS THE SAME COVERAGE, exercised rather than assumed:
  # it shares a helper and a discriminator with the round-trip gate, and
  # "it is the same code" is the reasoning this campaign keeps convicting.
  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  PATH="$vstub/svok:$vpath"; hash -r
  sv_envelope_fresh_step > "$vout" 2>&1
  vcheck "a python that imports pyslang RUNS freshness" "$( [ -e "$vstub/SVRAN" ] && echo ran || echo none )" "ran"
  vcheck "  ...and it is a pass, not a skip"       "${pass[*]}" "sv-envelope-fresh"

  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  PATH="$vstub/svno:$vpath"; hash -r
  GITHUB_ACTIONS= sv_envelope_fresh_step > "$vout" 2>&1
  vcheck "no pyslang off a CI host is a named SKIP" "${skip[*]}" "sv-envelope-fresh"
  vcheck "  ...naming staleness, not drift"        "$(grep -c 'not envelope staleness; pyslang' "$vout")" "1"
  vcheck "  ...and the harness never ran"          "$( [ -e "$vstub/SVRAN" ] && echo ran || echo none )" "none"

  rm -f "$vstub/SVRAN"; pass=(); fail=(); skip=()
  GITHUB_ACTIONS=true sv_envelope_fresh_step > "$vout" 2>&1
  vcheck "no pyslang ON a runner is a FAILURE"     "${fail[*]}" "sv-envelope-fresh"
  vcheck "freshness is called as a full step"      "$(grep -c '^sv_envelope_fresh_step$' "$0")" "1"
  vcheck "  ...and never as a maybe"               "$(grep -cE '^maybe(_lean)? .*sv-envelope-fresh' "$0")" "0"

  # THE TWO GATES WIRED 2026-08-24, both directions where a direction exists.
  vcheck "lean-comment-forms is a full step"     "$(grep -c '^step  "lean-comment-forms" python3 harness/lean_comment_forms.py$' "$0")" "1"
  vcheck "  ...and never a maybe"                "$(grep -cE '^maybe(_lean)? .*lean_comment_forms' "$0")" "0"
  vcheck "  ...called with NO arguments"         "$(grep -c 'lean_comment_forms.py$' "$0")" "1"
  vcheck "backlog-headings is a full step"       "$(grep -c '^step  "backlog-headings" backlog_headings$' "$0")" "1"
  # ANCHORED TO THE DEFINITION.  A bare count matched this block's own fixture
  # invocation too and read 2 — the fixture-is-not-enforcement trap, inside the
  # row meant to enforce.
  vcheck "  ...and renders WITHOUT writing"      "$(grep -c '^backlog_headings() { bash tools/backlog-index.sh --stdout --strict' "$0")" "1"
  # A conforming fixture passes; a malformed one FAILS.  Without the second
  # row this gate could be wired to something that can never go red.
  vbl="$vstub/bl"; mkdir -p "$vbl"
  printf '## 2026-01-01-x-1 — a conforming entry\n' > "$vbl/x.md"
  bash tools/backlog-index.sh --backlog "$vbl" --stdout --strict > /dev/null 2>&1
  vcheck "a conforming backlog PASSES --strict"  "$?" "0"
  printf '## SPEC COVERAGE — a standing header\n' >> "$vbl/x.md"
  bash tools/backlog-index.sh --backlog "$vbl" --stdout --strict > /dev/null 2>&1
  vcheck "  ...and a malformed heading FAILS it" "$?" "3"

  # FRESHNESS, ITS OWN ROWS AND ITS OWN FIXTURE: a written index is in sync, a
  # hand-edited one has DRIFTED.  Kept apart from the heading rows on purpose,
  # so a failure names which promise broke.
  # ANCHORED TO THE INVOCATION LINE.  A bare substring count matched this row
  # itself and read 2 -- the same self-matching trap as the --stdout row, and
  # the third time this session that a row counted its own text.
  # RE-ANCHORED when layer 3 gained the view (qol-80): the invocation now
  # starts with the `cd`, and the row that asserts it runs has to follow it
  # there.  Still anchored at column 0 of the INVOCATION, so it cannot match
  # this line -- the self-matching trap this row's own history records.
  vcheck "the comment-form gate's own rows run"  "$(grep -c '^  ( cd "$view" && selftest_report lean_comment_forms.py python3 harness/lean_comment_forms.py --self-test )' "$0")" "1"
  vcheck "backlog-index-fresh is its own step"     "$(grep -c '^step  \"backlog-index-fresh\" backlog_index_fresh$' "$0")" "1"
  vcheck "  ...checking freshness, not headings"   "$(grep -c 'strict' <<< "$(grep '^backlog_index_fresh()' "$0")")" "0"
  vbi="$vstub/bi"; mkdir -p "$vbi"
  printf '## 2026-01-01-y-1 — an entry\n' > "$vbi/y.md"
  bash tools/backlog-index.sh --backlog "$vbi" --dir "$vstub" > /dev/null 2>&1
  bash tools/backlog-index.sh --backlog "$vbi" --dir "$vstub" --check > /dev/null 2>&1
  vcheck "a freshly written index is in sync"      "$?" "0"
  printf '\nhand-edited\n' >> "$vbi/INDEX.md"
  bash tools/backlog-index.sh --backlog "$vbi" --dir "$vstub" --check > /dev/null 2>&1
  vcheck "  ...and a hand-edit is DRIFT"           "$?" "1"

  PATH="$vpath"; hash -r; rm -rf "$vstub"
  echo "verify-guards: $vok ok, $vbad failed"
  [ "$vbad" = "0" ] || exit 1
  exit 0
fi

# --list / --list-targets: answer and run nothing.
if [ "$LIST" = 1 ]; then
  for p in "${PHASE_ORDER[@]}"; do
    ci_wants "$p" && printf '%s\t%s\t%s\n' "$p" "${PHASE_CLASS[$p]}" "${PHASE_LANE[$p]}"
  done
  exit 0
fi
if [ "$LIST_TARGETS" = 1 ]; then
  # CI's lake-build target list, by lane; with --changed-from, the Examples
  # files a change can reach: a changed file's own directory, the importers of
  # a changed LeanModels/Sv file (tools/check_sv_chain.sh --dependents), and
  # every file of the lane when any other LeanModels file changed.
  changed=""
  if [ -n "$CHANGED_FROM" ]; then
    changed="$(python3 tools/ci_known_red.py changed --base "$CHANGED_FROM" --worktree)" || {
      echo "ci.sh: --list-targets could not diff against $CHANGED_FROM" >&2; exit 2; }
  fi
  deps=""
  sv_changed="$(printf '%s\n' "$changed" | grep '^LeanModels/Sv/.*\.lean$' || true)"
  if [ -n "$sv_changed" ]; then
    # shellcheck disable=SC2086
    deps="$(bash tools/check_sv_chain.sh --dependents $sv_changed)" || {
      echo "ci.sh: --list-targets could not read the SV import graph" >&2; exit 2; }
  fi
  other_lean="$(printf '%s\n' "$changed" | grep '^LeanModels/.*\.lean$' | grep -v '^LeanModels/Sv/' || true)"
  # The SV smoke set is always in the lane's list, changed or not, so that an
  # SV pre-push never builds zero examples.
  smoke="$(sv_smoke_targets)"
  while IFS=$'\t' read -r lane line; do
    if [ "${#SEL_LANES[@]}" -gt 0 ] && [ "$lane" != lib ]; then
      case " ${SEL_LANES[*]} " in *" $lane "*) ;; *) continue ;; esac
    fi
    for t in $line; do
      case "$t" in
        Examples/*)
          if [ -n "$CHANGED_FROM" ] && [ -z "$other_lean" ] && \
             ! printf '%s\n' "$smoke" | grep -qxF "$t"; then
            m="${t%.lean}"; m="${m//\//.}"; m="${m/Examples.system-verilog/Examples.«system-verilog»}"
            printf '%s\n' "$changed" | grep -q "^${t%/*}/" || \
              printf '%s\n' "$deps" | grep -qxF "$m" || continue
          fi ;;
      esac
      printf '%s\n' "$t"
    done
  done < <(lake_target_groups)
  exit 0
fi

# THE RESULTS DIRECTORY: one log and one verdict file per phase.
if [ -n "$RESULTS_ARG" ]; then
  CI_RESULTS="$RESULTS_ARG"
  mkdir -p "$CI_RESULTS" || { echo "ci.sh: cannot create $CI_RESULTS" >&2; exit 2; }
else
  CI_RESULTS="$(mktemp -d "${TMPDIR:-/tmp}/ci-results.XXXXXX")" || exit 2
fi
CI_RESULTS="$(cd "$CI_RESULTS" && pwd)"
echo "ci.sh: results in $CI_RESULTS; selection: ${CI_FILTER:- every phase}"

step  "conflict-markers" conflict_markers
step  "argv-guards"     argv_guards
step  "ci-entrypoint-tests" python3 tools/test_ci_entrypoint.py
step  "ci-aggregate-tests" python3 tools/test_ci_aggregate.py
step  "ci-fast-guard-tests" python3 tools/test_ci_fast_guards.py
step  "sv-ci-wiring-tests" python3 tools/test_sv_ci_wiring.py
step  "cpp-ci-wiring-tests" python3 tools/test_cpp_ci.py
step  "xcelium-probe-tests" python3 harness/sv/test_xcelium_probe.py
step  "xcelium-golden-tests" python3 harness/sv/test_xcelium_golden.py
step  "xcelium-compare-tests" python3 harness/sv/test_xcelium_compare.py
step  "sv-refusals-tests" python3 tools/test_gen_sv_refusals.py
step  "sv-refusals-register" python3 tools/gen_sv_refusals.py --check
step  "sv-refusal-transition-gate" python3 tools/check_sv_refusal_transitions.py --base "${CHANGED_FROM:-}"
step  "sv-oracle-admission-tests" python3 harness/sv/test_oracle_admission.py
step  "sv-oracle-disagreement-tests" python3 harness/sv/test_oracle_disagreements.py
step  "sv-audit6-row-tests" python3 harness/sv/test_audit6_rows.py
step  "sv-alias-battery-tests" python3 harness/sv/test_alias_battery.py
step  "sv-legacy-runner-tests" python3 harness/sv/test_legacy_runner.py
step  "rv-core-census-tests" python3 harness/rv/core_census.py --self-test
step  "ci-oracle-admission-tests" python3 harness/sv/test_ci_oracle_admission.py
step  "spectre-probe-tests" python3 harness/spice/test_spectre_probe.py
step  "tool-self-tests" selftests
step  "ci-selftest-report-tests" python3 tools/test_ci_selftests.py
# The known-red judgement's own both-ways rows, then the committed file
# against the phase table and the phases this script registers.
step  "ci-known-red-tests" python3 tools/ci_known_red.py --self-test
step  "ci-known-red-file" python3 tools/ci_known_red.py validate
step  "ci-instrument-tests" python3 tools/test_instruments.py
step  "notebook-cache-tests" python3 tools/test_notebook_cache.py
step  "py-onboarding-imports" python3 tools/test_python_onboarding.py
step  "py-divergence-probe-tests" python3 harness/test_pyc_divergence_probe.py
step  "py-refusal-census-tests" python3 harness/test_refusal_census.py
step  "python-check-tests" python3 tools/test_python_check.py
lake_smoke_step
maybe_lean "sv-seqcycle-build" LeanModels/Sv/SeqCycle.lean \
  lake build LeanModels.Sv.SeqCycle
lake_build_step
step  "py-float-boundary-tests" python3 harness/test_float_boundary.py
step  "notebook-dependency-tests" python3 tools/test_notebook_dependencies.py
step  "py-declared-divergences" python3 harness/pyc_divergence_probe.py
step  "py-harness"      python3 harness/diff_test.py --no-build
step  "py-envelope-fresh" python3 harness/envelope_fresh.py --tier python $(envelope_scope py-envelope-fresh python)
# The same rows through the interpreter the THEOREMS are about
# (Semantics.lean; the runner's is Monadic/). Its tier is narrower, so a
# refusal passes; a wrong answer fails exactly as above.
step  "py-proof-interpreter" python3 harness/diff_test.py --no-build --proof-interpreter
step  "py-refusal-census" python3 harness/refusal_census.py --whitelist --scripts --no-build --runner .lake/build/bin/leanmodels-run
# leanpy: whole PROGRAMS against CPython. Fails only on a DIVERGENCE (the
# model ran a file and disagreed) — a loud refusal is a result, and the
# completeness percentage it prints is telemetry, not a gate.
maybe "leanpy-survey"   harness/leanpy_survey.py  python3 harness/leanpy_survey.py
# The published coverage page (docs/python-coverage.md) is regenerated from
# the differential suite and the grammar census; a tier change that moves
# coverage must move the page too.
step  "py-coverage-fresh" python3 harness/coverage_page.py --check
step  "language-progress-fresh" python3 harness/language_progress.py --check
# Curated examples (Examples/python/README.md), plus scalar and sequence proofs:
# none of their declarations may rest on `sorryAx` or native computation.
# Reads the oleans the build step produced.
# A SPLIT example's proof.lean only imports its proof_part*.lean workers and
# declares nothing, and the census refuses an empty module, so a split
# example is scanned through its parts (c9539a362 split float_lab).
py_examples_axioms() {
  local mods=() e lp p parts
  for e in add my_abs midpoint tri gcd fib nested_flow rsa_inverse bench_bisect bench_statistics int_string string_repeat tuple_repeat decimal_render range_render bool_lab divmod_lab repr_lab fstring_repr ellipsis_lab float_lab exc_handlers_lab exc_ancestors_lab; do
    mods+=("Examples.python.$e.spec")
    parts=(Examples/python/"$e"/proof_part*.lean)
    if [ -e "${parts[0]}" ]; then
      for p in "${parts[@]}"; do mods+=("Examples.python.$e.$(basename "$p" .lean)"); done
    else
      mods+=("Examples.python.$e.proof")
    fi
  done
  # The scheduled target-group jobs build on isolated runners.  Their Lake
  # caches are not available in this harness job, so make the exact modules
  # consumed by the census available here before invoking Lean.  On a
  # developer host the A11 gate keeps this phase on the existing no-build
  # path, as it does for the other Lean-backed CI phases.
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    lake -q --log-level=error build "${mods[@]}" || return
  fi
  lp=$(ls -d .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean 2>/dev/null | paste -sd:)
  python3 harness/lean_axiom_census.py --modules "${mods[@]}" --lean-path "$lp" --gate -o /dev/null
}
step  "py-examples-axioms" py_examples_axioms
step  "extractor-tests" python3 extractors/python/test_extract.py
cpp_extractor_step
step "cpp-comparison-tests" python3 extractors/cpp/test_compare_ast.py
cpp_structured_binding_wall_step
c_s3_cleanroom_step
maybe_lean "sv-library-build" LeanModels/Sv/Kernel/NdSound.lean \
  sv_library_build
c_differential_step
c_audit8_differential_step
step  "leanpy-cache-tests" python3 tools/test_leanpy.py
step  "spice-extractor-tests" python3 extractors/spice/test_extract.py
sv_round_trip_step
sv_envelope_fresh_step
maybe "spice-dram-bank-256x32-source" Examples/spice/dram_bank_256x32/generate.py \
  python3 Examples/spice/dram_bank_256x32/generate.py --check
maybe_lean "spice-dram-bank-256x32-adversarial" harness/spice/dram_bank_256x32_source_test.lean \
  bash -c 'lake -q --log-level=error build LeanModels.Spice.DramBank256x32 && lake env lean --run harness/spice/dram_bank_256x32_source_test.lean'
maybe_lean "spice-dram-sense-adversarial" harness/spice/dram_sense_amp_source_test.lean \
  bash -c 'lake -q --log-level=error build LeanModels.Spice.DramDifferentialSense && lake env lean --run harness/spice/dram_sense_amp_source_test.lean'
maybe_lean "circuit-equation-provenance" harness/spice/equation_provenance_test.py \
  bash -c 'lake -q --log-level=error build LeanModels.Circuit.Surface && python3 harness/spice/equation_provenance_test.py'
# The Verilog-A extractor drives a pinned OpenVAF checkout (gitignored, ~785MB
# with build tree) — present on lab hosts, absent on stock runners.
maybe "verilog-a-extractor-tests" extractors/veriloga/openvaf_ast/Cargo.toml python3 extractors/veriloga/test_extract.py
maybe "docs-check"      tools/docs_check.py       python3 tools/docs_check.py
# THE PUBLIC TREE CARRIES NO PRIVATE SITE NAMES (internal hosts, tools,
# organizations, per-user paths).  The guard holds sha256 digests, never the
# names; scripts that need a site read environment variables instead.
maybe "private-names"   tools/check_private_names.py python3 tools/check_private_names.py
# THE ANALOG LANE'S COMMENT-FORM GATE.  A full step: the file is tracked, it
# needs no arguments (its root defaults to `.`), it runs no Lean and touches
# no network — the only `lake` in it is `".lake" not in f.parts`, an exclusion.
step  "lean-comment-forms" python3 harness/lean_comment_forms.py
# HEADING SHAPE, now that the tree is at zero malformed.  `--stdout` renders
# without WRITING, so CI never dirties the tree; the rendered index is
# discarded and only the warnings (stderr) and the exit code matter.  Scoped
# deliberately to headings: `--check` would also gate INDEX freshness, which
# is a different promise and not this step's to make.
backlog_headings() { bash tools/backlog-index.sh --stdout --strict >/dev/null; }
step  "backlog-headings" backlog_headings
# INDEX FRESHNESS, A SEPARATE PROMISE AND THEREFORE A SEPARATE STEP.  `--check`
# regenerates and diffs: docs/backlog/INDEX.md is GENERATED and committed, so a
# stale one is a file that matches no tree.  It is deliberately NOT folded into
# the step above: "the headings are well-formed" and "the generated file is
# current" fail for different reasons and get fixed by different people, and a
# step that can go red for two unrelated reasons tells its reader neither.
# stdout is dropped (the in-sync line); the DRIFT report and its diff are on
# stderr and stay visible.
backlog_index_fresh() { bash tools/backlog-index.sh --check >/dev/null; }
step  "backlog-index-fresh" backlog_index_fresh
maybe "notebooks"       tools/run_notebooks.py    python3 tools/run_notebooks.py
# RV lane: differential validation of LeanModels/Rv against the pinned
# sail-riscv reference emulator (prebuilt release binary under
# tools/rv-oracle/, gitignored; absent on stock runners — the fetch URL is
# in tools/rv-oracle/README.md and in harness/rv/diff_test.py's docstring).
RV_SAIL="${RV_SAIL_SIM:-tools/rv-oracle/sail-riscv-Linux-x86_64/bin/sail_riscv_sim}"
if ! ci_wants rv-harness; then
  :
elif [ -x "$RV_SAIL" ]; then
  maybe "rv-harness" harness/rv/diff_test.py python3 harness/rv/diff_test.py --no-build
else
  echo "=== [rv-harness] SKIP (sail_riscv_sim not present at $RV_SAIL)"; skip+=("rv-harness")
fi

# The PicoRV32 receipt is evaluated entirely by Lean.  The Python wrapper only
# decompresses the pinned transcript and starts the kernel evaluator.
maybe "rvfi-conformance" harness/rv/picorv32_rvfi_conformance.py \
  python3 harness/rv/picorv32_rvfi_conformance.py

# The simulator sections below run only when one of their phases is selected.
# Their guards are NOT indented: harness/sv/test_ci_oracle_admission.py reads
# the admission block verbatim, from its first line to its own `fi`.
SV_SIM_PHASES="xcelium-probe xcelium-oracle sv-harness sv2-harness sv2-ecanon-harness
  sv2-round1-xcelium-golden sv2-ecanon-elemwrite sv2-ecanon-schedule-battery
  sv2-picorv32-e-run sv2-picorv32-input-e-run
  sv2-darkriscv-sim sv2-darkriscv-e-run sv2-serv-sim sv2-serv-e-run sv2-quark-sim
  sv2-quark-e-run sv-signed-harness"
# shellcheck disable=SC2086
if ci_wants $SV_SIM_PHASES; then

# SV lane: prefer Icarus when installed (generic CI and license-free local
# runs); otherwise use Xcelium on lab hosts. Unexpected mismatches and
# tool errors remain hard failures; exact declared oracle gaps are reported
# separately by the harnesses (docs/sv-oracle-disagreements.md).
xcelium_ready=0
if command -v xrun >/dev/null 2>&1; then
  echo "=== [xcelium-probe] python3 harness/sv/xcelium_probe.py"
  python3 harness/sv/xcelium_probe.py
  xcelium_status=$?
  if [ "$xcelium_status" -eq 0 ]; then
    pass+=("xcelium-probe")
    xcelium_ready=1
  elif [ "$xcelium_status" -eq 77 ]; then
    echo "=== [xcelium-oracle] SKIP (Xcelium license unavailable)"; skip+=("xcelium-oracle")
  else
    fail+=("xcelium-probe")
  fi
else
  echo "=== [xcelium-oracle] SKIP (xrun not found)"; skip+=("xcelium-oracle")
fi

if command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
  maybe "sv-harness" harness/sv/diff_test.py python3 harness/sv/diff_test.py --sim iverilog
elif [ "$xcelium_ready" -eq 1 ]; then
  maybe "sv-harness" harness/sv/diff_test.py python3 harness/sv/diff_test.py --sim xrun
else
  echo "=== [sv-harness] SKIP (no admitted simulator: Icarus or licensed Xcelium unavailable)"; skip+=("sv-harness")
fi
# sv-0.2 semantic tier: per-feature probes + real-core transactions (ff_one,
# popcnt, alu_div, fifo, register_file_ff). --sim auto uses every simulator
# on PATH; the case-inside probe is Xcelium-only (Icarus cannot parse it).
if [ "$xcelium_ready" -eq 1 ]; then
  maybe "sv2-harness" harness/sv/diff_test2.py python3 harness/sv/diff_test2.py --sim "${SV_SIM:-auto}"
elif command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
  maybe "sv2-harness" harness/sv/diff_test2.py python3 harness/sv/diff_test2.py --sim "${SV_SIM:-iverilog}"
else
  echo "=== [sv2-harness] SKIP (no admitted simulator: Icarus or licensed Xcelium unavailable)"; skip+=("sv2-harness")
fi
# Canonical E has its own receipts.  Keep this set scoped to rows whose exact
# evaluator or edge-control semantics must be exercised directly, instead of
# silently routing them through run2.
if [ "$xcelium_ready" -eq 1 ] || { command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; }; then
  maybe "sv2-ecanon-harness" harness/sv/diff_test2.py python3 harness/sv/diff_test2.py \
    --sim "${SV_SIM:-iverilog}" --backend ecanon --no-xcheck \
    --case async_reset_ff_profile --case async_reset_comb_profile \
    --case negedge_e --case event_control_repro_ecanon \
    --case n1m_neg_pmix_ecanon --case n1m_neg_pmix_ecanon_posedge \
    --case o3_param_f3 --case o3_lparam_f3 --case o3_gen_f3 \
    --case timed_event_loop_e --case preemptive_profile_blocking_refuse --case internal_clock_e \
    --case issue13_staged_e --case issue13_s2_exposed_e --case issue13_s3_default_e \
    --case issue13_s4_assign_e --case issue13_s5_local_e --case issue13_comb_default_override_e \
    --case issue13_time_zero_input_comb_e --case issue13_legacy_event_writer_race_e \
    --case issue13_time_zero_quiesce_gclk --case issue13_time_zero_quiesce_gclk2 \
    --case issue13_event_assign_gclk --case issue13_event_assign_gclk2
  maybe "sv2-round1-xcelium-golden" harness/sv/diff_test2.py python3 harness/sv/diff_test2.py \
    --sim "${SV_SIM:-iverilog}" --golden --golden-strict --no-xcheck \
    --case package_signed_struct_elem_e --case mixed_array_edge_e \
    --case unsupported_part_target_e --case signed_packed_array_target_e
  # Continuous element writes of packed arrays on canonical E (sem2/packed_element_assign_e);
  # the default run above covers the same rows on run2.
  maybe "sv2-ecanon-elemwrite" harness/sv/diff_test2.py python3 harness/sv/diff_test2.py \
    --sim "${SV_SIM:-iverilog}" --backend ecanon --no-xcheck \
    --case pea_2d --case pea_3d --case pea_ranges --case pea_bits --case pea_add \
    --case pea_partial --case pea_oob --case pea_xidx --case pea_neg --case pea_neg1 \
    --case pea_xlabel --case pea_port --case pea_param \
    --case pea_param_n3w5 --case pea_param_n4w2 --case pea_param_nz \
    --case pea_param_nz_lo5w2 --case pea_param_nz_lo0w4 --case pea_oor_bits --case pea_oor_param \
    --case pea_oor_lit --case pea_oor_comb \
    --case pea_oor_ff --case pea_oor_read --case pea_oor_read_neg
  # Issue 13: the canonical-E schedule battery (sem2/issue13_battery).  Race rows
  # pin the obligations of the race's own kind and the executor's trace; a
  # simulator taking another order the standard allows is OPEN RACE, not a match.
  maybe "sv2-ecanon-schedule-battery" harness/sv/schedule_battery.json python3 harness/sv/diff_test2.py \
    --sim "${SV_SIM:-iverilog}" --backend ecanon --no-xcheck --cases harness/sv/schedule_battery.json
else
  echo "=== [sv2-ecanon-harness] SKIP (no admitted simulator)"; skip+=("sv2-ecanon-harness")
  echo "=== [sv2-round1-xcelium-golden] SKIP (no admitted simulator)"; skip+=("sv2-round1-xcelium-golden")
  echo "=== [sv2-ecanon-elemwrite] SKIP (no admitted simulator)"; skip+=("sv2-ecanon-elemwrite")
  echo "=== [sv2-ecanon-schedule-battery] SKIP (no admitted simulator)"; skip+=("sv2-ecanon-schedule-battery")
fi
if [ "$xcelium_ready" -eq 1 ] && command -v iverilog >/dev/null 2>&1 && command -v vvp >/dev/null 2>&1; then
  maybe "sv2-picorv32-e-run" Examples/system-verilog/cores/picorv32/e_run_check.py python3 Examples/system-verilog/cores/picorv32/e_run_check.py
  maybe "sv2-picorv32-input-e-run" Examples/system-verilog/cores/picorv32/e_run_input_check.py python3 Examples/system-verilog/cores/picorv32/e_run_input_check.py
  maybe "sv2-darkriscv-sim" Examples/system-verilog/cores/darkriscv/check.py python3 Examples/system-verilog/cores/darkriscv/check.py
  maybe "sv2-darkriscv-e-run" Examples/system-verilog/cores/darkriscv/e_check.py python3 Examples/system-verilog/cores/darkriscv/e_check.py
  if [ -n "${SERV_ROOT:-}" ]; then
    maybe "sv2-serv-sim" Examples/system-verilog/cores/serv/check.py python3 Examples/system-verilog/cores/serv/check.py
  else
    echo "=== [sv2-serv-sim] SKIP (SERV_ROOT is not configured)"; skip+=("sv2-serv-sim")
  fi
  if [ -n "${SERV_ENVELOPE:-}" ]; then
    maybe "sv2-serv-e-run" Examples/system-verilog/cores/serv/e_check.py python3 Examples/system-verilog/cores/serv/e_check.py
  else
    echo "=== [sv2-serv-e-run] SKIP (SERV_ENVELOPE is not configured)"; skip+=("sv2-serv-e-run")
  fi
  if [ -n "${QUARK_ROOT:-}" ] && [ -n "${QUARK_ENVELOPE:-}" ]; then
    maybe "sv2-quark-sim" Examples/system-verilog/cores/quark/check.py python3 Examples/system-verilog/cores/quark/check.py
    maybe "sv2-quark-e-run" Examples/system-verilog/cores/quark/e_check.py python3 Examples/system-verilog/cores/quark/e_check.py
  else
    echo "=== [sv2-quark-sim] SKIP (QUARK_ROOT and QUARK_ENVELOPE are required)"; skip+=("sv2-quark-sim" "sv2-quark-e-run")
  fi
else
  echo "=== [sv2-picorv32-e-run] SKIP (Icarus and licensed Xcelium are required)"; skip+=("sv2-picorv32-e-run" "sv2-picorv32-input-e-run" "sv2-darkriscv-sim" "sv2-darkriscv-e-run" "sv2-serv-sim" "sv2-serv-e-run" "sv2-quark-sim" "sv2-quark-e-run")
fi

if command -v iverilog >/dev/null 2>&1 && py="$(sv_python)"; then
  maybe "sv-signed-harness" harness/sv/signed_diff_test.py "$py" harness/sv/signed_diff_test.py --no-build
else
  echo "=== [sv-signed-harness] SKIP (Icarus and a pyslang frontend are required)"; skip+=("sv-signed-harness")
fi

fi # end of the SV simulator guard

# SPICE lane: ngspice is the floating-point differential oracle for the exact
# rational DC solver and the analog validation oracle for switch-level gates.
SPICE_SIM_PHASES="spice-harness spice-switch-harness spice-transient-harness spice-rlc-transient
  spice-parser-agreement spice-typed-dc spice-ac-ngspice spice-amp-ngspice
  spice-loaded-inverter-ngspice spice-dram-1t1c-ngspice spice-dram-bank-ngspice
  spice-dram-bank-256x32-ngspice spice-dram-sense-ngspice"
# shellcheck disable=SC2086
if ! ci_wants $SPICE_SIM_PHASES; then
  :
elif command -v ngspice >/dev/null 2>&1 || [ -x "$HOME/.local/bin/ngspice" ]; then
  maybe "spice-harness" harness/spice/diff_test.py python3 harness/spice/diff_test.py --no-build
  maybe "spice-switch-harness" harness/spice/switch_diff_test.py python3 harness/spice/switch_diff_test.py
  maybe "spice-transient-harness" harness/spice/transient_test.py python3 harness/spice/transient_test.py
  maybe "spice-rlc-transient" harness/spice/rlc_transient_test.py python3 harness/spice/rlc_transient_test.py
  maybe "spice-parser-agreement" harness/spice/parser_agreement.py python3 harness/spice/parser_agreement.py
  maybe "spice-typed-dc" harness/spice/typed_dc_test.py python3 harness/spice/typed_dc_test.py
  maybe "spice-ac-ngspice" harness/spice/ac_test.py python3 harness/spice/ac_test.py --sim ngspice
  maybe "spice-amp-ngspice" harness/spice/amp_test.py python3 harness/spice/amp_test.py
  maybe "spice-loaded-inverter-ngspice" harness/spice/loaded_inverter_transient_test.py python3 harness/spice/loaded_inverter_transient_test.py --sim ngspice
  maybe "spice-dram-1t1c-ngspice" harness/spice/dram_1t1c_transient_test.py python3 harness/spice/dram_1t1c_transient_test.py --sim ngspice
  maybe "spice-dram-bank-ngspice" harness/spice/dram_bank_2x2_transient_test.py python3 harness/spice/dram_bank_2x2_transient_test.py --sim ngspice
  maybe "spice-dram-bank-256x32-ngspice" harness/spice/dram_bank_256x32_transient_test.py python3 harness/spice/dram_bank_256x32_transient_test.py --sim ngspice
  maybe "spice-dram-sense-ngspice" harness/spice/dram_sense_amp_transient_test.py python3 harness/spice/dram_sense_amp_transient_test.py --sim ngspice
else
  echo "=== [spice-harness] SKIP (ngspice not found)"; skip+=("spice-harness")
  echo "=== [spice-switch-harness] SKIP (ngspice not found)"; skip+=("spice-switch-harness")
  echo "=== [spice-transient-harness] SKIP (ngspice not found)"; skip+=("spice-transient-harness")
  echo "=== [spice-rlc-transient] SKIP (ngspice not found)"; skip+=("spice-rlc-transient")
  echo "=== [spice-parser-agreement] SKIP (ngspice not found)"; skip+=("spice-parser-agreement")
  echo "=== [spice-typed-dc] SKIP (ngspice not found)"; skip+=("spice-typed-dc")
  echo "=== [spice-ac-ngspice] SKIP (ngspice not found)"; skip+=("spice-ac-ngspice")
  echo "=== [spice-amp-ngspice] SKIP (ngspice not found)"; skip+=("spice-amp-ngspice")
  echo "=== [spice-loaded-inverter-ngspice] SKIP (ngspice not found)"; skip+=("spice-loaded-inverter-ngspice")
  echo "=== [spice-dram-1t1c-ngspice] SKIP (ngspice not found)"; skip+=("spice-dram-1t1c-ngspice")
  echo "=== [spice-dram-bank-ngspice] SKIP (ngspice not found)"; skip+=("spice-dram-bank-ngspice")
  echo "=== [spice-dram-bank-256x32-ngspice] SKIP (ngspice not found)"; skip+=("spice-dram-bank-256x32-ngspice")
  echo "=== [spice-dram-sense-ngspice] SKIP (ngspice not found)"; skip+=("spice-dram-sense-ngspice")
fi

# Spectre is proprietary and unavailable on stock GitHub runners. Lab hosts
# run it as an independent second oracle when both the binary and a license are
# available. An installed but unlicensed binary is infrastructure absence, not
# evidence that a circuit disagrees with Spectre.
spectre_steps=(
  "spectre-harness"
  "spice-ac-spectre"
  "spice-amp-spectre"
  "verilog-a-spectre"
  "spice-loaded-inverter-spectre"
  "spice-dram-1t1c-spectre"
  "spice-dram-bank-spectre"
  "spice-dram-bank-256x32-spectre"
  "spice-dram-sense-spectre"
)
skip_spectre_steps() {
  local reason="$1" name
  for name in "${spectre_steps[@]}"; do
    echo "=== [$name] SKIP ($reason)"
    skip+=("$name")
  done
}

if ! ci_wants spectre-probe "${spectre_steps[@]}"; then
  :
elif command -v spectre >/dev/null 2>&1 || \
    [ -x "${SPECTRE_BIN:-/opt/cadence/installs/SPECTRE231/bin/spectre}" ]; then
  if ! command -v spectre >/dev/null 2>&1; then
    export PATH="$(dirname "${SPECTRE_BIN:-/opt/cadence/installs/SPECTRE231/bin/spectre}"):$PATH"
  fi
  echo "=== [spectre-probe] python3 harness/spice/spectre_probe.py"
  python3 harness/spice/spectre_probe.py
  spectre_probe_status=$?
  if [ "$spectre_probe_status" -eq 0 ]; then
    pass+=("spectre-probe")
    maybe "spectre-harness" harness/spice/spectre_test.py python3 harness/spice/spectre_test.py
    maybe "spice-ac-spectre" harness/spice/ac_test.py python3 harness/spice/ac_test.py --sim spectre
    maybe "spice-amp-spectre" harness/spice/amp_test.py python3 harness/spice/amp_test.py --sim spectre
    maybe "verilog-a-spectre" harness/veriloga/spectre_test.py python3 harness/veriloga/spectre_test.py
    maybe "spice-loaded-inverter-spectre" harness/spice/loaded_inverter_transient_test.py python3 harness/spice/loaded_inverter_transient_test.py --sim spectre
    maybe "spice-dram-1t1c-spectre" harness/spice/dram_1t1c_transient_test.py python3 harness/spice/dram_1t1c_transient_test.py --sim spectre
    maybe "spice-dram-bank-spectre" harness/spice/dram_bank_2x2_transient_test.py python3 harness/spice/dram_bank_2x2_transient_test.py --sim spectre
    maybe "spice-dram-bank-256x32-spectre" harness/spice/dram_bank_256x32_transient_test.py python3 harness/spice/dram_bank_256x32_transient_test.py --sim spectre --full
    maybe "spice-dram-sense-spectre" harness/spice/dram_sense_amp_transient_test.py python3 harness/spice/dram_sense_amp_transient_test.py --sim spectre
  elif [ "$spectre_probe_status" -eq 77 ]; then
    skip_spectre_steps "Spectre license unavailable"
  else
    fail+=("spectre-probe")
    skip_spectre_steps "Spectre readiness probe failed"
  fi
else
  skip_spectre_steps "spectre not found"
fi

# A selected phase that was decided without `step` (a SKIP, or a probe that
# ran inline) still gets its verdict file, so the table names every phase.
for name in ${skip[@]+"${skip[@]}"}; do
  ci_wants "$name" || continue
  [ -e "$CI_RESULTS/$name.json" ] && continue
  python3 tools/ci_known_red.py skip --results "$CI_RESULTS" --phase "$name" \
    --reason "skipped (see the console line for why)" || true
  ran+=("$name")
done
for name in ${pass[@]+"${pass[@]}"} ${fail[@]+"${fail[@]}"}; do
  ci_wants "$name" || continue
  [ -e "$CI_RESULTS/$name.json" ] && continue
  rc=0; case " ${fail[*]+${fail[*]}} " in *" $name "*) rc=1 ;; esac
  : > "$CI_RESULTS/$name.log"
  python3 tools/ci_known_red.py record --results "$CI_RESULTS" --phase "$name" \
    --rc "$rc" --log "$CI_RESULTS/$name.log" || true
  ran+=("$name")
done

echo
echo "==================== CI SUMMARY ===================="
echo "PASS: ${pass[*]:-none}"
echo "SKIP: ${skip[*]:-none}"
echo "FAIL: ${fail[*]:-none}"
if [ "${#ran[@]}" -eq 0 ]; then
  echo "ci.sh: the selection (${CI_FILTER:-every phase}) ran no phase; nothing was verified."
  exit 3
fi
check_args=(--results "$CI_RESULTS")
for name in "${ran[@]}"; do check_args+=(--phase "$name"); done
[ "${GITHUB_ACTIONS:-}" = "true" ] && check_args+=(--annotate)
echo
echo "==================== PHASE VERDICTS (tools/ci_known_red.tsv) ===================="
python3 tools/ci_known_red.py check "${check_args[@]}"
verdict=$?
echo "ci.sh: per-phase logs and verdicts are in $CI_RESULTS"
exit "$verdict"
