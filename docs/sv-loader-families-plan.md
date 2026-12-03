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
inputs. This keeps include resolution inside Slang's parser invocation and
does not parse include text separately.

The package-function constant-context fixture is part of the related
constant-evaluation family in
`Examples/system-verilog/sem2/wall_function_constant_context/`. The
interface-member event reproducer remains the next concrete loader item. The
hierarchy and task/function rows are planned together with the existing
function-call admission and the constant-evaluation family.

The measurement's parser identity is pyslang 11.x (`pyslang-11`). The
language version is IEEE 1800-2023. Include roots are derived from the
parser source-file list and passed as `-I` arguments to the approved
extractor.
