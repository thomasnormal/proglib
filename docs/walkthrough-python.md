# Python walkthrough

*Moved here from the repository README on 2026-12-09; the text is unchanged apart from link paths. It describes the tree as of the dates it mentions.*

## v0: the Python vertical slice

The workflow — the **three-file example layout**
(`Examples/<language>/<name>/`):

1. Put a pure Python file in its own example directory: `Examples/python/tri/tri.py`.
   No annotations; nothing in it knows Lean exists.
2. Run the extractor:
   `python3 extractors/python/extract.py Examples/python/tri/tri.py`
   This emits `Examples/python/tri/tri.json` — the AST envelope, next to the
   source — and nothing else.
3. Write two Lean files beside it. `spec.lean` is the readable contract:
   the program load, the `#py_check` non-vacuity runs, and every theorem
   *statement*, each proved `:= by proofs`. `proof.lean` holds the real
   proofs. `lake build` ingests the JSON at elaboration time, defines
   `tri : Module` as a literal AST term, and checks everything.

Proof work iterates in **pure Lean**: edit `spec.lean`/`proof.lean`,
rebuild. The extractor re-enters the loop only when the `.py` itself
changes (then re-run step 2 to refresh the envelope).

### Example: `Examples/python/tri/`

```python
# Examples/python/tri/tri.py (the whole program)
def tri(n):
    total, i = 0, 0
    while i <= n:
        total += i
        i += 1
    return total
```

```lean
-- Examples/python/tri/spec.lean (excerpt)
load_program tri from "Examples/python/tri/tri.json"

#py_check tri(10) = 55
#py_check tri(0) = 0
...
theorem tri_total (n : PyInt) (hn : 0 ≤ n) : tri(n) ==> n * (n + 1) / 2 := by proofs
```

The theorem says: for every `n ≥ 0`, running the *actual Python program*
through the verified interpreter terminates and returns `n(n+1)/2`. And the
proof — in `Examples/python/tri/proof.lean`, where the statement is restated under
the same name (Lean has no forward declarations; the spec-side `:= by proofs`
resolves the twin and typechecks the duplication) — is only the content no
tactic can invent: the loop invariant, the decreasing measure, and closing
arithmetic:

```lean
-- Examples/python/tri/proof.lean
theorem tri_total (n : PyInt) (hn : 0 ≤ n) : tri(n) ==> n * (n + 1) / 2 := by
  py_vcgen [tri]
    (inv := fun (total i : Int) => 0 ≤ i ∧ i ≤ n + 1 ∧ 2 * total = i * (i - 1))
    (dec := fun (total i : Int) => (n + 1 - i).toNat)
  case ret =>
    obtain rfl : i' = n + 1 := by omega
    grind
  all_goals grind
```

That is the *entire* proof — the same invariant and measure a pure-Lean
proof of the same fact would need
([`omega`](https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Omega.html)/[`grind`](https://lean-lang.org/doc/reference/latest/The--grind--tactic/)
close the arithmetic residue). No `Val`, no fuel, no AST. `spec.lean` also
carries the derived `@[spec]` corollary forms; the `proofs` tactic is
defined in `LeanModels/Python/Surface.lean`.

The `@[spec]` corollaries are **partial correctness**: *if* the
fuel-bounded interpreter returns a value, that value is `n(n+1)/2`. That
shape can be vacuously true if the interpreter never returns `.ok` (bug,
wrong tier, whatever). Hence the **`#py_check` non-vacuity convention**:
every spec file opens by running the function on concrete inputs and
checking the results at elaboration time, so the "if" side is demonstrably
inhabited before any theorem is trusted.

**Inline mode — also available.** Theorems can instead live in
`# lean[ … # ]` comment blocks inside the `.py` itself; the extractor then
also generates a companion `.lean` file with the blocks spliced in
verbatim. Exactly one example stays in this mode as its end-to-end
showcase — `Examples/python/sum_to/` (source `sum_to.py`, generated companion
`SumTo.lean`; it is also the spec-surface acceptance-test artifact).

The runner and differential harness close the loop:

```
lake exe leanmodels-run Examples/python/tri/tri.json tri 10      # one-line JSON result
python3 harness/diff_test.py                              # Lean vs CPython on harness/cases.json
```

For Python-only work, after building the Python targets, run:

```console
./check.sh --python-only
```

This runs both Python interpreters against CPython, whole-file/script tests,
refusal/coverage/axiom gates, Python tooling tests, shared documentation, and
the two Python tutorial notebooks without running other language harnesses.
Its summary explicitly reports the scoped check and any skipped build.
Local builds continue to use `tools/triad.sh`; see [CONTRIBUTING.md](../CONTRIBUTING.md)
for build and artifact-reuse options.

The repository-wide check used by CI is:

```
bash tools/ci.sh
```

which runs the Lean build, the CPython differential harness, the extractor
tests, the docs checker, the notebooks, and the SV differential harness
(skipped only when no simulator is on PATH). Every phase has a class and a
lane in `tools/ci_phases.tsv`: CI runs the `--fast` phases (no Lean, no built
runner, no simulator) on every push and the rest twice a day, and a lane's
pre-push runs the same phases (`tools/ci.sh --fast --lane sv`,
`--phase NAME`, `--changed-from REV`). Each phase gets its own verdict,
judged against `tools/ci_known_red.tsv`: a red that file does not list fails,
and so does an entry whose item is green again.

`tools/docs_check.py` keeps the documentation honest: every path-marked code
block in `docs/`, this README, and `AGENTS.md` must match the referenced file
verbatim (marker convention in the script's header). Records
(`docs/backlog/**` and `docs/backlog-archive.md`) are left out, because they
quote the tree as it was.

`tools/check_private_names.py` keeps private site names (internal hosts and
tools, private organizations, per-user machine paths) out of this public tree:
it compares the sha256 of every word and two-word compound of every tracked
text file against a list of digests (the names themselves are not stored) and
runs in CI next to the docs checker. Scripts that need such a site read
environment variables instead (`SV_XCELIUM_SSH_HOST`, `SV_XCELIUM_GATE`).

## Real-world demo: `python-rsa`'s modular inverse, proved as shipped

`Examples/python/rsa_inverse/` vendors `extended_gcd` and `inverse` from
**python-rsa 4.9.1 byte-verbatim** (provenance and segment hashes in the
file header; authenticity re-verified against an independent re-download):

```python
# Examples/python/rsa_inverse/rsa_inverse.py (inverse function)
def inverse(x: int, n: int) -> int:
    """Returns the inverse of x % n under multiplication, a.k.a x^-1 (mod n)

    >>> inverse(7, 4)
    3
    >>> (inverse(143, 4) * 143) % 4
    1
    """

    (divider, inv, _) = extended_gcd(x, n)

    if divider != 1:
        raise NotRelativePrimeError(x, n, divider)

    return inv
```

The spec proves total correctness of that routine:

```lean
-- Examples/python/rsa_inverse/spec.lean
theorem inverse_spec (x n : PyInt) (hx : 0 < x) (hn : 1 < n)
    (hco : Int.gcd x n = 1) :
    ∃ r : PyInt, 0 ≤ r ∧ r < n ∧ (r * x) % n = 1 ∧
      rsa_inverse.inverse(x, n) ==> r := by proofs
```

```lean
-- Examples/python/rsa_inverse/spec.lean
theorem inverse_no_raise (x n : PyInt) (hx : 0 < x) (hn : 1 < n)
    (hco : Int.gcd x n = 1) (e : PyErr) :
    ¬ rsa_inverse.inverse(x, n) ==>! e := by proofs
```

The proof (`Examples/python/rsa_inverse/proof.lean`, ~140 non-comment
lines behind the 137-line spec — down from ~330 before the VC walker) is
built around one object — the loop invariant over the six loop variables,
supplied as a clause to a single `py_vcgen` call:

```lean
-- Examples/python/rsa_inverse/proof.lean (the loop clauses)
  py_vcgen [rsa_inverse, evalBinOpH, PyVCGen.binOpBeqBitAnd,
    …
    (inv := fun (a b x y lx ly : Int) =>
      0 < a ∧ 0 ≤ b ∧ Int.gcd a b = Int.gcd A B ∧
      lx * A + ly * B = a ∧ x * A + y * B = b ∧ EgcdPhase A B a b x y lx ly)
    (dec := fun (a b x y lx ly : Int) => b.toNat)
```

— gcd preservation, the two Bézout identities, and a sign-alternation
block (`EgcdPhase`: the coefficient pairs flip signs each iteration) whose
magnitude bounds are what make the post-loop wrap land in range. The
manual rule instantiation, threshold plumbing, and first-iteration unroll
that the pre-walker proof needed are all gone — the walker derives them.

Two things make this more than an exercise. First, `inverse` contains a
`raise NotRelativePrimeError` — an out-of-tier construct — and the proof
handles it by **unreachability**: under `gcd x n = 1` symbolic execution
never enters that branch, so full language coverage is not required to
prove real functions, only the reachable code. Second, proving the loop
surfaced a fact about the shipped library: the textbook Bézout identity
`i*a + j*b = gcd` is **false** for its outputs — the post-loop
negative-coefficient wrap shifts them (`extended_gcd(3, 7) = (1, 5, 1)`,
and `5·3 + 1·7 = 22 ≠ 1`). The honest contract, and what the proof
establishes, is *modular* Bézout (`(i*a) % b = gcd % b` with the wrap
ranges) — which is exactly what `inverse` needs, so the library is
correct, but its real invariant is subtly different from the one its
docstring implies. That distinction is invisible to testing.


## Python tier limitations (honest list)

Anything outside the modelled tier is representable (it becomes an
`Unsupported` node) but evaluates to a loud refusal, `Res.unsupported`, with
a message naming the construct. The admitted tier is differentially tested
against CPython 3.9
([harness/diff_test.py](../harness/diff_test.py)); the measured, per-construct
table is [docs/python-coverage.md](python-coverage.md). The main gaps:

- **Numeric gaps.** Ints are arbitrary precision and exact; binary64 floats
  and true division have an admitted slice. Complex literals still refuse.
- **Bytes gaps.** Immutable bytes literals and sequence operations are
  modelled. Numeric parsing, decoding/methods, explicit bytes iterators,
  and bytes percent formatting remain loud unfinished work.
- **Imports**: only `import time`, `from itertools import count` and
  `from collections import namedtuple` are admitted; any other import refuses
  the program. Most real-world scripts stop here.
- **Classes**: plain classes with `__init__` and methods, and namedtuples
  (including `class P(namedtuple(…))`) are modelled. Inheritance,
  metaclasses, decorators and user-defined dunders beyond `__init__` refuse.
- **Builtins and methods**: a fixed set is modelled (`len`, `sorted`, `max`,
  `min`, `abs`, `int`, `print`, `str`, `ord`, `chr`, `range`, `enumerate`,
  `sum`, `any`, `all`, `list`, `tuple`, `dict`, `set`, `next`, `iter`, …);
  every other CPython builtin refuses by name. Sets support construction,
  membership and `len` only, because their iteration order is not modelled.
- **Fuel.** Runs are fuel-bounded; `==>` theorems prove
  termination, while `~~>` states the strengthened partial form (every run
  times out or returns exactly `v`). The bare "if it returns `.ok`" form is
  deliberately not offered.
