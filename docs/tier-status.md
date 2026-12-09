# Tier status notes and roadmap

*Moved here from the repository README on 2026-12-09; the text is unchanged apart from link paths. It describes the tree as of the dates it mentions.*

## C++ tier status

The C++ tier prerelease is **v0.1.232 (2026-11-04)**. Tag `cpp-v0.1.232` identifies
the release commit on `master`; see the [C++ changelog](cpp-changelog.md).
The bounded surface admits translation roots and exact-path namespace,
function, parameter, record, field, variable, enum, typedef, type-alias,
namespace-alias, using, template declaration and template specialization
metadata, typed integral objects,
boolean, null-pointer, character, floating, string and integer literal
metadata, declaration references and `this` expressions,
requires-expression and requirement metadata, temporary materialization and
cleanup metadata, dynamic allocation and release metadata, initialization and
conversion wrapper metadata, and static, thread,
automatic, and dynamic storage lifetimes;
rung 3 also
executes selected integral callable expressions, including bounded comparisons,
bounded `sizeof`/`alignof`,
integral casts, direct calls, `noexcept`, and rung-4 control statements,
void returns, forward labels, bounded local scopes, and a local-reference
alias witness. Its checked-in differential corpus has 1537 rows and its grammar census has 24
witnesses, with 1520 MATCH, 7 REFUSE, 0 DIVERGE/TIMEOUT, and 10 ORACLE results in
the current host run. See the [C++ coverage](cpp-coverage.md)
and [rung status](cpp-rung-status.md) pages.

## SystemVerilog tier status

The SystemVerilog tier prerelease is **v0.1.46 (2026-10-28)**. Tag
`sv-v0.1.46` identifies the release commit on `master`; see the
[SV changelog](sv-changelog.md) and [measured SV coverage](sv-coverage.md).
The self-check surface has 395 differential rows (389 matches and 6 recorded
refusals), 218 grammar witnesses (100 MATCH and 118 REFUSE), and a
22,065-path corpus measurement of 5,719 clean files, 16,279 partial files,
and 67 include skips.


## Roadmap (not built — do not expect it in this tree)

- **Verilog-AMS**: unified analog/digital source parsing, connect-module
  insertion, and superdense mixed-signal execution are explicitly deferred.
  The active analog HDL frontend is Verilog-A. See
  [`docs/backlog.md`](backlog.md) for the prerequisites and assurance
  gates.
- **SystemVerilog beyond M0** (the built slice is described above): event-driven
  time (`initial`, `#` delays), hierarchy/instantiation, and the full-LRM tiers
  measured by the 21k-test conformance census (`docs/sv-corpus-coverage.md`) —
  frequency-ordered, like the Python tier roadmap. See `docs/sv-design-m0.md`
  and `docs/sv-integration-checklist.md` for what is deliberately deferred.
- **C++ and Rust lanes**: same pipeline (Clang / syn frontends → envelope →
  deep embedding → tiered interpreter).
- **`mvcgen` integration**: hook the spec layer into Lean's verification
  condition generator instead of hand-rolled Hoare reasoning.
- **Python beyond the current tier**: a module system (most real-world
  imports reach C extension modules), general class inheritance and MROs.
