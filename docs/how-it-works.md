# How proglib is built: four coverage axes

*Moved here from the repository README on 2026-12-09; the text is unchanged apart from link paths. It describes the tree as of the dates it mentions.*

## Design: four decoupled coverage axes

Coverage on each axis grows independently; nothing on a lower axis blocks a
higher one, and nothing is ever silently faked.

1. **Parse coverage** — borrow each language's own frontend (CPython `ast`,
   Clang, slang, syn). Extractors are thin dumpers into a standardized JSON
   envelope ([docs/envelope-schema.md](envelope-schema.md)).
2. **Representation coverage** — full ASTs in Lean; constructs outside the
   supported vocabulary become `Unsupported` nodes, so ingestion never fails.
3. **Semantic coverage** — tiered, executable, definitional interpreters that
   fail *loudly* (`Res.unsupported`) outside the supported tier. Coverage is
   measured on real corpora.
4. **Proof coverage** — the spec/Hoare layer lags semantics, by design.

**The oracle principle:** all nondeterminism is an explicit oracle parameter of
the semantics. Irrelevant for straight-line Python; essential for
SystemVerilog, where the simulation scheduler's choices become a quantified
argument and theorems can range over *all* legal schedules.

**Validation:** the interpreter is differentially tested against the real
implementation (CPython here) on shared test cases — the semantics is checked
against ground truth, not against our own reading of the spec.

See [docs/DESIGN.md](DESIGN.md) for the full normative contract.

## Repo layout (file by file)

| Path | What |
|---|---|
| `docs/DESIGN.md` | Authoritative interface contract (names, signatures, formats) |
| `docs/envelope-schema.md` | JSON envelope schema (v0.1, Python payload) |
| `LeanModels/Core/Basic.lean` | Language-neutral core (`Span`) |
| `LeanModels/Python/Ast.lean` | Python AST inductives |
| `LeanModels/Python/Json.lean` | Envelope JSON → AST ingestion |
| `LeanModels/Python/Semantics.lean` | Fuel-based definitional interpreter |
| `LeanModels/Python/Logic.lean` | `ToExpr`, `load_program` macro, `CallsTo`, `@[spec]` |
| `LeanModels/Python/Tests.lean` | Interpreter smoke tests (`#guard` / `#eval`) |
| `LeanModels/Spice.lean` | Mathlib-enabled SPICE lane umbrella |
| `LeanModels/Circuit/**` | Analysis-independent relational assurance core |
| `LeanModels/VerilogA/**` | Typed Verilog-A contribution lowering |
| `extractors/python/extract.py` | Extractor + `# lean[` scanner + companion generator (inline mode) |
| `extractors/veriloga/` | Pinned OpenVAF typed-AST projection; no handwritten Verilog-A parser |
| `Examples/python/<name>/` | Python examples: pure `.py` source + generated envelope + hand-written `spec.lean` and `proof.lean` |
| `Examples/system-verilog/<name>/` | SystemVerilog examples: pure `.sv` source + generated envelope + hand-written `spec.lean` and `proof.lean` |
| `Examples/spice/<name>/` | SPICE examples: pure `.cir` component + hand-written `spec.lean` and `proof.lean` |
| `Examples/python/sum_to/` | The one inline-mode example: `# lean[` blocks in `sum_to.py` + generated companion `SumTo.lean` |
| `Main.lean` | `leanmodels-run` CLI (typed calls, `--batch`, leanpy's `--script` / `--script-batch`) |
| `tools/leanpy` | Run an arbitrary Python FILE under the Lean semantics: extract → interpret → stdout + exit status (`--compare` against CPython, including exception class) |
| `harness/leanpy_survey.py` | Completeness as a measured number: MATCH/DIVERGE/REFUSE/TIMEOUT over a corpus, with refusal telemetry |
| `harness/` | Differential tests: Python vs CPython, SV vs Xcelium/Icarus, and circuit semantics vs ngspice/Spectre |
| `tools/docs_check.py` | Docs drift checker: path-marked doc code blocks must match the tree |
| `tools/check_private_names.py` | Private-name guard: no internal host, tool, organization or user path in any tracked file |

Toolchain: `leanprover/lean4:v4.35.0` (pinned). The package depends on
the matching Mathlib release, `v4.35.0` (`lakefile.toml`). The Python and SystemVerilog
semantics use core Lean only; Mathlib is imported by the SPICE proof surface
(exact algebra automation; its semantics, MNA solver, and generated
certificates remain computable definitions over core `Rat`) and by two Python
example proofs (`bench_statistics`, `nested_flow`). Extractor/harness require
only Python ≥ 3.9 stdlib; the differential oracle is pinned to CPython 3.9
(`python3.9` on `PATH`; `LEANPY_CPYTHON` overrides).
