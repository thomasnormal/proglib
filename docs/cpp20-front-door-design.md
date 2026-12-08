# C++20 front-door design decision

This note records the decision from the C++20 front-door wall report. The
pinned frontend is Clang 21.1.8. The two clean-room source hashes are
`a342937824960429b37c2864c64a53ce671f87ee89067803ab10f6c0a1b2d45a` for the
scalar multiply-accumulate source and
`f9a5085db9fde2ec3a82038e6d707e9e3263483d4d24b3fd37920f70b795e2cc` for the
array-template source.

## Observed front door

Clang accepts the scalar source with `-std=c++20` and `-std=c++23`, both with
exit status 0. It also accepts the array-template source with `-std=c++20`,
with exit status 0. The C-family extractor rejects `--std c++20` at its CLI and
admits only `c17`, `c23`, and `c++23`. The separate C++ AST extractor invokes
Clang with a fixed `-std=c++23` argument. A scalar C++23 envelope was produced
successfully. The template source was not used as a semantic result because its
header-expanded JSON AST exceeded the local extraction observation window. No
plugin crash or model value is claimed from that incomplete run.

The report's earlier structured-type refusal is a producer/consumer schema
mismatch when a structured probe emits a parser-native `TypeLayout` observation
alongside `StructuredType` and expression rows. The current tree's structured
record validator already names `TypeLayout` as an admitted record and validates
its declaration identity, dimensions, bounds, and layout fields. The
record-layout consumer retains those rows by declaration identity. Existing
self-tests and determinism checks cover `TypeLayout` validation and malformed
rows. The stale proposal that simply filters `TypeLayout` rows would discard
layout evidence needed by the C VLA route, so it is not applied.

A bounded local replay of the pinned Clang frontend's JSON AST dump now separates
this from the plugin wall. The template source completes `-std=c++20` with exit
status 0 and a 51,964,889-byte AST dump, and completes `-std=c++23` with exit
status 0 and a 56,485,461-byte AST dump. Both runs use `-fsyntax-only`, produce
no diagnostics, and finish within the 120-second bound. This establishes that
the parser and template syntax are accepted. It does not establish structured
probe success because the first rebuild attempt used the stale held-branch
probe sources and an incomplete header path. The pinned development environment
contains the generated Clang headers and matching libraries. Rebuilding the four
plugins from the current public-master probe sources succeeds under the pinned
8 GiB gate. The source hashes are `679083fc`, `943453b7`, `6d40842b`, and
`14e999df` for string, record-layout, floating-bits, and structured-type probes.
The resulting plugin hashes are recorded by the build receipt and all extractor,
structured-type, record-layout, floating-bits, and `leanc` self-tests pass. A
fresh replay with those rebuilt public-master plugins separates the remaining
wall further. The scalar source now extracts successfully. The template source
still makes Clang exit 139 inside `structured_type_probe.so`, while the same
pinned Clang AST dump without the plugin exits 0 and produces a 56,485,461-byte
JSON AST with no diagnostics. The crash stack terminates in the structured probe
before it emits a record. This is a plugin traversal crash on the template AST,
not a C++20 edition refusal or a parser syntax failure. Until the traversal is
made total for template declarations and `std::array`, the extractor must keep
refusing this source and must not consume a partial AST.

## Decision

The front door remains strict C++23. We do not add a flag that parses C++20 and
then labels the envelope C++23. A future C++20 survey may admit a source only
when a recorded common-subset predicate holds. That predicate must exclude
edition-sensitive syntax, feature-test branches, overloads selected from
edition-sensitive headers, and standard-library contracts whose meaning can
change between N4861 and N4950. The envelope must retain the requested edition
as an explicit field before any C++20 rows are admitted. A C++23 parse of a
C++20 source is therefore a measured source-compatibility result for the
predicate, never a blanket C++20 semantics claim.

For structured observations, `TypeLayout` stays on the structured probe
channel because it is parser-native evidence consumed by the C VLA and layout
paths. The producer and consumer share one versioned record schema. Every
record kind is validated before use, parser declaration identity is the only
join key, and an unknown kind refuses loudly. No filtering, source-text
reparsing, offset join, or spelling-based fallback is allowed. A schema change
must update the validator and its malformed-row regression together.

## Follow-up order

1. Keep the C++23 scalar front-door result as the current evidence.
2. Add a dedicated C++20 edition field and common-subset checker only after a
   corpus census shows that the predicate is worth its maintenance cost.
3. If the structured probe schema changes, update the producer and validator in
   one audited slice with a TypeLayout, QualType, malformed-row, and unknown-kind
   matrix. Do not revive the stale filtering patch.
4. Investigate the template extraction wall separately with a pinned plugin
   build. Until that build and its native rows exist, classify the template as
   an extraction wall and make no semantic admission claim.
