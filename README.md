# proglib

**proglib** is a Lean 4 library for proving things about programs as they are written: Python, SystemVerilog, C
and (early) C++ and Rust. You point it at a source file. The language's own parser reads the file, the result
becomes a Lean term, and a semantics that follows the language's reference gives that term its meaning. You then
state a theorem about the program and the Lean kernel checks your proof.

It is to programs what Mathlib is to mathematics: definitions, lemmas and tactics, not a push-button verifier.

> [!WARNING]
> **Research prerelease.** There is no stable API (the library is still imported as `LeanModels`; this repository
> was `lean-surfaces` until 2026-11-10 and old links redirect). Each semantics is tested against a reference
> implementation, but none has had an independent external audit. A construct outside the modelled part of a
> language is refused by name, so most large real programs do not load yet; the table under
> [Languages](#languages) gives the measured numbers. Known wrong answers are tracked as
> [issues](https://github.com/thomasnormal/proglib/issues).

## What a proof looks like

**Python.** The program is an ordinary file; nothing in it knows Lean exists.

```python
# Examples/python/tri/tri.py (the whole program)
def tri(n):
    total, i = 0, 0
    while i <= n:
        total += i
        i += 1
    return total
```

The specification loads the program, runs it on concrete inputs (so the theorem cannot be vacuous), and states the
theorem: for every `n ≥ 0` the program terminates and returns `n(n+1)/2`.

```lean
-- Examples/python/tri/spec.lean (excerpt)
load_program tri from "Examples/python/tri/tri.json"

#py_check tri(10) = 55
#py_check tri(0) = 0
...
theorem tri_total (n : PyInt) (hn : 0 ≤ n) : tri(n) ==> n * (n + 1) / 2 := by proofs
```

The proof supplies what no tactic can invent, the loop invariant and the decreasing measure. The rest is arithmetic.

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

**SystemVerilog.** The same idea, with the width a parameter. The design:

```systemverilog
// Examples/system-verilog/first_theorem/half_add.sv
// A W-bit array of half adders, written with continuous assignments: the combinational example of README.md.
module half_add #(parameter int W = 4)
  (input logic [W-1:0] a, b, output logic [W-1:0] s, c);
  assign s = a ^ b;
  assign c = a & b;
endmodule
```

The theorem covers every width `W`, every simulator schedule the standard allows and every stimulus: whenever the
inputs hold known values `u` and `v`, the outputs hold `u ^ v` and `u & v`. Bits may be `0`, `1`, `x` or `z`, as
in IEEE 1800.

```lean
-- Examples/system-verilog/first_theorem/half_add_proof.lean (excerpt)
load_design_sv2 ha from "Examples/system-verilog/first_theorem/half_add.sv.json"
...
theorem ha_correct (W : Nat) (hW : 1 ≤ W) (hR : (W : Int) < 2147483648) :
    ha.sem W ⊨₂ spec2 fun _ tr => ∀ (k : Nat) (st : SvState), tr[k]? = some st →
      ∀ (u v : BitVec W), SvState.lookup st "a" = some (LVec.ofBitVec u) →
        SvState.lookup st "b" = some (LVec.ofBitVec v) →
        SvState.lookup st "s" = some (LVec.ofBitVec (u ^^^ v)) ∧
          SvState.lookup st "c" = some (LVec.ofBitVec (u &&& v)) := by
```

The worked recipe for both this module and a clocked register is
[From a SystemVerilog module to its first kernel-checked theorem](Examples/system-verilog/first_theorem/README.md).

## What you can do with it

| You want to | How |
| --- | --- |
| Run a whole Python file under the Lean semantics and compare it with CPython | `lake build leanmodels-run`, then `tools/leanpy --compare FILE.py` |
| Prove a property of a Python function for every input | [tutorial](docs/tutorial/index.md), starting at [first run](docs/tutorial/01-first-run.md) and [first theorem](docs/tutorial/02-first-spec.md) |
| Prove a property of a SystemVerilog module for every parameter value and every legal schedule | the [first-theorem recipe](Examples/system-verilog/first_theorem/README.md) |
| See whether your file is inside what is modelled | [check what the extractor supports](docs/howto/check-what-the-extractor-supports.md); per-language coverage pages below |
| Check a design against an instruction-set model | the RISC-V model, [docs/rv-model.md](docs/rv-model.md), and the retirement-interface refinement library, [docs/rvfi-e-refinement.md](docs/rvfi-e-refinement.md) |
| Use the library from your own Lake project | [below](#using-proglib-from-your-own-project) |
| Point an AI prover at it | [AGENTS.md](AGENTS.md) is the operating manual for proof agents: goal shapes, tactics, failure modes |

What it does not do: it has no automatic mode that needs no specification, it does not prove RTL equivalent to a
gate netlist, and it does not answer for a construct it does not model. It refuses instead.

## Languages

<!-- LANGUAGE_PROGRESS:START -->
<!-- GENERATED by harness/language_progress.py — do not edit. -->

These bars use each tier's checked-in differential corpus: `MATCH` rows divided by all rows, rounded to one decimal place. The linked coverage pages are the source of truth; this table is regenerated by `harness/language_progress.py`.

| Language | Completion | Current measurement |
| --- | --- | --- |
| Python | <progress value="94.4" max="100" aria-label="94.4% complete">94.4%</progress> **94.4%** | 4,981 / 5,274 differential rows ([coverage](docs/python-coverage.md)); proof interpreter: 4,894 / 5,274 |
| C | <progress value="67.5" max="100" aria-label="67.5% complete">67.5%</progress> **67.5%** | 1,426 / 2,114 survey rows ([survey](docs/c-survey.md)) |
| C++ | <progress value="0.2" max="100" aria-label="0.2% complete">0.2%</progress> **0.2%** | 4 / 1,761 differential rows ([coverage](docs/cpp-coverage.md)) |
| Rust | not measured | Experimental and paused: one slice of rustc MIR; its 30-program audit is not a coverage measurement ([slice 1](docs/rust-slice1.md)) |
| SystemVerilog | <progress value="92.2" max="100" aria-label="92.2% complete">92.2%</progress> **92.2%** | 590 / 640 differential self-check rows ([coverage](docs/sv-coverage.md)) |
<!-- LANGUAGE_PROGRESS:END -->

How to read the table: a row counts programs of a test corpus on which the Lean semantics and the reference
implementation agree. It measures the semantics, not how much of the language has proof tooling.

| Language | Parser (never ours) | Tested against | Where to look |
| --- | --- | --- | --- |
| Python | CPython 3.9 `ast` | CPython 3.9 | [coverage](docs/python-coverage.md), [walkthrough](docs/walkthrough-python.md), [statement forms](docs/spec-surface.md) |
| SystemVerilog | [Slang](https://github.com/MikePopoloski/slang) | Icarus Verilog and Xcelium | [coverage](docs/sv-coverage.md), [public designs that load](docs/sv-real-designs.md), [changelog](docs/sv-changelog.md) |
| C (GNU17) | Clang | the programs of `gcc.c-torture/execute` | [survey](docs/c-survey.md), [admitted subset](docs/c-admitted-subset.md) |
| C++ | Clang | natively compiled Clang builds | [coverage](docs/cpp-coverage.md), [rung status](docs/cpp-rung-status.md); early |
| Rust | rustc MIR | Miri | [slice 1](docs/rust-slice1.md); an experiment, paused |

**Unvalidated lanes.** The Go, ES (JavaScript), Ada, SPICE and Verilog-A lanes are unvalidated: an audit against the [engineering rules](AGENTS.md#engineering-rules-every-lane) on 2026-11-05 found silent wrong answers in each ([issue #11](https://github.com/thomasnormal/proglib/issues/11)). Do not rely on their results until that issue is closed.

## Quickstart (Python tier)

You need git, CPython 3.9 (`python3.9` on your PATH), and [elan](https://github.com/leanprover/elan)
(the Lean toolchain manager). Linux and macOS.

```console
$ curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
$ git clone https://github.com/thomasnormal/proglib && cd proglib
$ MATHLIB_NO_CACHE_ON_UPDATE=1 lake build Examples.python.tri.spec
```

The build fetches the pinned toolchain and the package sources, compiles the Python proof dependencies and checks
the `tri` theorems shown above. Expect a few minutes on a fresh machine. It compiles no other language and no
Mathlib module (the variable skips Mathlib's cache download, which these proofs do not need).

Do not start with a bare `lake build`: it builds every language and every example (about 45 minutes, and it
compiles Mathlib unless you first run `lake exe cache get`).

Next steps:

- **Prove your own Python function**: [tutorial 01](docs/tutorial/01-first-run.md) (write, extract, load, run) and
  [tutorial 02](docs/tutorial/02-first-spec.md) (first theorem).
- **Run a whole Python file** under the Lean semantics: `lake build leanmodels-run`, then
  `tools/leanpy --compare FILE.py`. A file outside the modelled tier is refused, never answered wrongly.
- **SystemVerilog**: the extractor needs `python3.12` with `pyslang` 11.x. Then, from the repository root:

  ```console
  $ lake build Examples/system-verilog/first_theorem/half_add_proof.lean
  ```

  and follow the [recipe](Examples/system-verilog/first_theorem/README.md) to do the same for your own module.

## Using proglib from your own project

Add the package to your `lakefile.toml`, pinned to a commit (there are no stable releases yet):

```toml
[[require]]
name = "lean-models"
git = "https://github.com/thomasnormal/proglib"
rev = "<a commit of master>"
```

Import only the language you need: `LeanModels.Python.Surface` (plus `LeanModels.Python.LoopTactic` or
`LeanModels.Python.VCTactic` for loops), or the `LeanModels.Sv.*` modules a recipe names. `LeanModels.Python`
imports the whole Python tier and `LeanModels` every language.

The steps are the same in every language:

1. **Extract.** Run the language's extractor on your source file. It writes a JSON *envelope*: the parser's tree,
   converted node for node, with the source's path and hash. Never edit an envelope, and never edit your program to
   get past the tool.
2. **Load.** `load_program` (Python) or `load_design_sv2` (SystemVerilog) reads the envelope when Lean elaborates
   your file and defines your program as a Lean term.
3. **Check it runs.** `#py_check f(10) = 55` style lines run the program at fixed inputs, so a later theorem is
   not vacuously true.
4. **State and prove.** Write the theorem in Lean. The tactics (`py_vcgen`, `sv_structure`, `sv_equations`, …)
   remove the bookkeeping and leave you the invariant and the mathematics.

[svGolf](https://github.com/thomasnormal/svgolf) is a public project that depends on proglib this way: its tasks
are Lean statements about SystemVerilog modules, and a ranked entry is a design with its proof.

## Why trust a theorem proved with it

A theorem here is only as good as three things, and the library is built so that you can inspect each of them.

1. **The proof is checked by the Lean kernel.** Tactics, lemmas and AI-written proof scripts are not trusted: a
   wrong one makes the build fail, it cannot make a false theorem pass. `sorry` is never allowed, and the examples
   report the axioms their theorems depend on.
2. **The program is the one you wrote.** Each language is read by its own parser (CPython's `ast`, Slang, Clang,
   rustc), never by one of ours, and the semantics is defined on that parser's nodes without rewriting the program
   into something simpler first. A SystemVerilog envelope records its source path and SHA-256, and
   `harness/sv_round_trip.py` regenerates every committed envelope and compares it byte for byte.
3. **The semantics follows the language's reference.** Each construct's case is written against its clause
   (IEEE 1800, ISO C, CPython's behaviour), is tested differentially against a reference implementation, and refuses what it does not
   model instead of approximating it. Where the language leaves a choice open (the order of simulator processes,
   evaluation order, `x` and `z` values), a theorem must hold for every choice.

The rules every language lane follows are in [AGENTS.md](AGENTS.md#engineering-rules-every-lane), and the design
is described in [docs/how-it-works.md](docs/how-it-works.md) and [docs/DESIGN.md](docs/DESIGN.md).

What this does **not** give you:

- No semantics here is proved against another formal model of its language; agreement with the reference
  implementation is measured on test corpora, and the coverage pages list known disagreements.
- A theorem says nothing about the compiler, the synthesizer or the machine that later runs your program.
- A statement can be weaker than you think. Read the statement, not the name of the theorem.

## Bugs found in public RTL

Defects in open-source designs that turned up while loading or proving them with this library. Each row links
the upstream report; "status" is upstream's.

| Date | Design | What was wrong | How it was found | Status |
| --- | --- | --- | --- | --- |
| 2026-11-23 | [DarkRISCV](https://github.com/darklife/darkriscv), `rtl/darkriscv.v` | The cycle and instruction counters (`CSRCLK`, `CSRINS`) were updated with blocking assignments in one clocked block and read by another on the same edge, so the value returned by `rdcycle`/`rdinstret` depended on the order in which a simulator runs the two blocks (IEEE 1800 leaves it open; IEEE 1364.1-2002 5.2.2 and Annex B.1 describe the hazard). | The SystemVerilog semantics requires a result to hold for every process order the standard permits, and refused the core at exactly this pair of blocks. On a reduced copy of the pattern, Icarus Verilog, Verilator and a synthesized netlist give different values; on the full core the simulators we ran happen to agree. | Reported as [issue 120](https://github.com/darklife/darkriscv/issues/120); fixed upstream the same day in `db801bd` (nonblocking assignments). |

## How it compares with other tools

Projects that put hardware into a proof assistant differ most in what a finished theorem is about: the source text
as the standard defines it (proglib, the HOL4 Verilog semantics), a synthesizer's reading of the source (ASIClib,
SymbiYosys), or a design written inside the prover (Sparkle, Kami, Kôika). The full table, compiled from each
project's public documentation, is in [docs/sv-tool-comparison.md](docs/sv-tool-comparison.md). For C and Rust,
[docs/c-family-anneal-comparison.md](docs/c-family-anneal-comparison.md) compares the approach with
[Anneal](https://github.com/google/anneal).

## Documentation map

| Document | What it covers |
| --- | --- |
| [Tutorial](docs/tutorial/index.md) | Six lessons from a first run to loops, exceptions and what to do when a proof fails (Python) |
| [SystemVerilog first theorem](Examples/system-verilog/first_theorem/README.md) | From a module to a kernel-checked theorem, clocked and combinational |
| [How-to pages](docs/howto/) | Adding a specification to existing code, checking what the extractor supports, running the differential harness |
| [Reference](docs/reference.md) | Exact elaborations, tactic, type and command-line index |
| [Statement forms](docs/spec-surface.md), [for SystemVerilog](docs/sv-spec-surface-2.md) | The shapes theorems take |
| [AGENTS.md](AGENTS.md) | Engineering rules for every language, and the operating manual for AI provers |
| [How it works](docs/how-it-works.md), [DESIGN.md](docs/DESIGN.md) | The four coverage axes, the envelope format, the normative contract |
| Walkthroughs: [Python](docs/walkthrough-python.md), [SystemVerilog](docs/walkthrough-systemverilog.md), [analog](docs/walkthrough-analog.md) | Longer worked examples that used to be on this page |
| [Tier status and roadmap](docs/tier-status.md) | Release notes per tier and what is not built |
| [CONTRIBUTING.md](CONTRIBUTING.md) | The development loop, checks and how to add an example |

## Repo layout

| Path | What |
|---|---|
| `LeanModels/<Language>/` | The semantics, loaders, lemmas and tactics of one language (`Python`, `Sv`, `C`, `Cpp`, `Rust`, …) |
| `LeanModels/Rv/`, `LeanModels/Refine/` | The RISC-V instruction-set model and the refinement library for processor cores |
| `extractors/<language>/` | Thin converters from each language's own parser to the JSON envelope |
| `Examples/<language>/<name>/` | A source file, its generated envelope, and hand-written `spec.lean` and `proof.lean` |
| `harness/` | Differential tests against the reference implementations, and the coverage measurements |
| `tools/` | `leanpy` (run a Python file under the Lean semantics), the CI driver, the documentation and private-name checks |
| `docs/` | Everything in the documentation map above |

A file-by-file table is in [docs/how-it-works.md](docs/how-it-works.md#repo-layout-file-by-file).

Toolchain: the Lean version in `lean-toolchain`, with the matching Mathlib release as a declared dependency
(`lakefile.toml`). The Python and SystemVerilog semantics use core Lean only. The extractors and harnesses need
Python 3.9 or later; the SystemVerilog extractor needs `python3.12` with `pyslang`.

## License

Apache License 2.0 — see [LICENSE](LICENSE). Some example programs are
third-party code vendored verbatim under their own licenses; they are
listed in [NOTICE](NOTICE).
