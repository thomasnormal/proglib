# Conformance loader families

The 2026-12-03 conformance measurement covered 28,352 private self-checking
tests on the testbench route. The route loaded 33.3 percent. Counts below are
the measured family partition. `sole` counts tests whose complete first-wall
set is in that family. `present` counts tests that mention the family among
their reported loader walls.

| order | family | sole | present | work |
|---:|---|---:|---:|---|
| 1 | parser, language version, and include search | 814 | 847 | use Slang's IEEE 1800-2023 mode and pass source include roots through the extraction harness |
| 2 | hierarchy, ports, interfaces, programs, packages, and compilation-unit items | 2,525 | 10,068 | admit source-shaped hierarchy nodes as a family |
| 3 | tasks and functions | 1,616 | 10,068 | continue the automatic-frame function admission with package and task rows |
| 4 | gates, UDPs, nets, and strengths | 812 | 1,477 | retain parser nodes and add their own state or a named refusal |
| 5 | fork/join and process control | 468 | 1,137 | add scheduler-owned process nodes and controls |
| 6 | time and event controls | 439 | 3,332 | extend the timed route with explicit region and event semantics |

The parser family is first because it is a frontend and harness boundary. The
extractor now sets `pyslang.LanguageVersion.v1800_2023` on every compilation
entry point. `harness/sv/diff_test2.py` passes each envelope source directory
as an explicit `-I` argument when it re-extracts probe and retained-loop
inputs. `harness/sv/regress_envelopes.py` uses the same source-derived roots
for its base/new extractor comparison. This keeps include resolution inside
Slang's parser invocation and does not parse include text separately.

The package-function constant-context fixture is part of the related
constant-evaluation family in
`Examples/system-verilog/sem2/wall_function_constant_context/`. The
interface-member event reproducer is now covered by
`Examples/system-verilog/sem2/event_on_interface_member/`. Its ordinary
envelope names the unsupported event as `SignalEventControl:clock`, while the
symbolic envelope retains `AlwaysEvent` with `b.clk`; neither path emits the
former `ExtractorInternal:KeyError`. Icarus Verilog 13.0 and Xcelium
24.03-s004 both produce `n=1`. The ordinary loader still refuses the separate
interface-instance node, so no interface semantics are claimed. The hierarchy
and task/function rows are planned together with the existing function-call
admission and the constant-evaluation family.

The measurement's parser identity is pyslang 11.x (`pyslang-11`). The
language version is IEEE 1800-2023. Include roots are derived from the
parser source-file list and passed as `-I` arguments to the approved
extractor.

## Public-head verification

On 2026-12-04, public master `3bc7eaadd` still carries the parser and
include-root changes. The SV extractor, envelope freshness, round-trip,
refusal-register, documentation, and private-name CI phases completed
successfully in workflow run `47344239801`. This verifies the implementation
at the public head; it does not claim a new run of the private 28,352-test
suite.

The public-head repair `54b7ac71f` was rechecked on 2026-12-04 after its
rebase. `python3 harness/sv/test_oracle_admission.py` ran all 27 focused
parser/include-root tests successfully under pyslang 11.0.0, and workflow
`47402740074` completed the full fast phase table successfully. The private
suite counts above remain the measured 2026-12-03 counts.

On 2026-12-05, public master `c081fbf7a` was rechecked with the same parser
boundary. `python3 harness/sv/test_oracle_admission.py` ran all 27 focused
parser/include-root tests successfully under pyslang 11.0.0. The extractor
reports `LanguageVersion.v1800_2023`, and the include-root helper deduplicates
source directories into explicit `-I` arguments in source-list order. The
nightly conformance snapshot for this date reports 28,355 tests, 9,248 loads,
5,651 answers, and 5,553 matches. Its family partition remains the measured
loader-wall table above, whose sole/present counts were last measured on
2026-12-03. No newer sole/present family counts are claimed here.

## Language-version measurement

On 2026-12-04, the committed corpus was re-extracted with pyslang 11.0.0
under both `v1800_2017` and `v1800_2023`. All 2,343 tracked `.sv` sources
extracted successfully in both modes. 2,339 envelopes were byte-identical.
The four differences are the signed loop-boundary fixtures below.

| source | observed 2017 shape | observed 2023 shape |
|---|---|---|
| `Examples/system-verilog/loopfuel_audit6/a6_inf_ge_min.sv` | 32-bit signed comparison and 32-bit wrapped minimum literal | 33-bit signed comparison after explicit signed resize |
| `Examples/system-verilog/loopfuel_audit6/a6_near_min.sv` | 32-bit signed comparison and 32-bit wrapped minimum literal | 33-bit signed comparison after explicit signed resize |
| `Examples/system-verilog/loopfuel_audit6/a6_near_min_ff.sv` | 32-bit signed comparison and 32-bit wrapped minimum literal | 33-bit signed comparison after explicit signed resize |
| `Examples/system-verilog/loopfuel_literal_fix/p1_near_min_ok.sv` | 32-bit signed comparison and 32-bit wrapped minimum literal | 33-bit signed comparison after explicit signed resize |

The 2023 setting is retained because the lane cites IEEE 1800-2023. The
differences are recorded rather than hidden by regenerating envelopes under
the older default.

## Include-root refusal boundary

On 2026-12-05 at public head `164159d72`, the clean-room
`generated_source_closure.sv` fixture was checked with the approved Slang
extractor under pyslang 11.0.0 and IEEE 1800-2023. It includes a deliberately
missing generated header. Extraction fails loudly with the parser diagnostic
`No such file or directory`, without producing an envelope. Icarus Verilog
13.0 and Xcelium 24.03-s004 independently reject the same source because the
include cannot be opened. No ordinary-route load or simulator match is
claimed. This confirms that source-derived `-I` roots are explicit search
inputs, not an implicit fallback for absent generated files.

## Interface-member event diagnostic

On 2026-12-05 at public head `c068ed715`, the handoff fixture
`event_on_interface_member.sv` was checked through both extractor entry
points. The ordinary envelope reports the named `SignalEventControl:clock`
refusal. The symbolic envelope retains the parser-native `AlwaysEvent` and its
`posedge b.clk` event before the ordinary loader reports
`InstanceSymbol:interface`. No `ExtractorInternal:KeyError` appears. Both
pinned simulators execute the source as `n=1`, Icarus Verilog 13.0 and Xcelium
24.03-s004. This closes the diagnostic wall while preserving the loud
interface-admission boundary.

## Current parser and include-root receipt

On 2026-12-06 at public head `d177d7b6d`, the focused parser/include
admission suite (`TMPDIR=<lane-local>/tmp python3
harness/sv/test_oracle_admission.py`) ran all 27 tests successfully. The approved frontend is
pyslang 11.0.0, with `LanguageVersion.v1800_2023` selected explicitly for
every compilation entry point. The differential harness derives one include
root from each source-file directory, removes duplicates while preserving
source-list order, and passes those directories as explicit `-I` arguments to
Slang. No include text is reconstructed or reparsed by the harness.

The loader-wall family partition above remains the latest private-suite
partition measured on 2026-12-03. Today's receipt verifies the parser and
include-path boundary used by that partition. It does not claim a new private
suite sole/present count.

## Current-day conformance snapshot

On 2026-12-06, the private conformance suite reported 28,367 self-checking
tests, with 5,620 loads and 5,494 matches. The parser boundary remains first
in the loader-family order. The approved frontend is pyslang 11.0.0 with
`LanguageVersion.v1800_2023`, and the extraction harness passes explicit
source-derived include roots as `-I` arguments after deduplicating them in
source-list order. The 2026-12-06 snapshot reports totals only. The sole and
present family counts in the table above remain the measured 2026-12-03
partition until a new family census is available.


## Current public-head parser/include receipt

At public head `bc986977b`, the focused parser/include admission suite ran all
27 tests successfully under pyslang 11.0.0 with
`LanguageVersion.v1800_2023`. The harness derives one include root per source
file, deduplicates roots in source-list order, and passes them as explicit
`-I` arguments to Slang. No include text is reconstructed or reparsed. The
private family sole/present partition remains the measured 2026-12-03 table
above.

## Package/default-constant differential family

The real-code proposal wall is covered by the design in
`docs/sv-family-package-default-constant-design.md`. Its package-qualified
unresolved constant and parameter-sized localparam cast are existing
constant-evaluation and explicit-cast families. The design requires one
scope-aware environment construction for package bindings, module defaults,
child overrides, and parameter-dependent widths before semantic changes begin.
The candidate test battery and its simulator receipt are recorded in
`docs/sv-family-package-default-constant-tests.md`.
