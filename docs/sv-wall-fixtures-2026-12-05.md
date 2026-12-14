# Clean-room loader-wall fixture inventory — 2026-12-05

## Current-head interface port and connection boundaries — 2026-12-08

At public head `7f6f24ade`, the fresh ordinary census of `interface_repro.sv`
retained `InterfacePortSymbol:InterfacePort` at the interface declaration and
`PortConnection:InterfacePortSymbol` at the `bus` connection before the named
`InstanceSymbol:interface: bus(clock)` refusal. The source also retains the
parser-native `HierarchicalValueExpression` for `bus.request`. The faithful
source receipt remains Icarus Verilog 13.0 frontend refusal and Xcelium
24.03-s004 source-only rows `1,0,0,0,x,z,1,1`; no ordinary interface semantics
or cross-simulator match is claimed.

## Current-head interface-instance boundary — 2026-12-08

At public head `48fba5ba6`, `interface_repro.sv` was rerun through the
ordinary batch route. Canonical E retained `InstanceSymbol:interface: bus(clock)`.
Icarus Verilog 13.0 rejected the faithful interface port declaration, while
Xcelium 24.03-s004 executed source-only rows `1,0,0,0,x,z,1,1`. No E value or
cross-simulator match is claimed.

## Current-head inout resolution boundary — 2026-12-08

At public head `c73ec2424`, the freshly extracted `inout_repro.sv` envelope
still reaches the named ordinary boundary
`decl 'pad': bidirectional inout net requires IEEE 1800-2023 §6.6 driver
resolution (PortSymbol:InOut)`. The ordinary route makes no bidirectional-net
choice. The unchanged source rows remain `z,1,x,x,0,1,x,1` for the driven pad
and observed value in both Icarus Verilog 13.0 and Xcelium 24.03-s004, as
recorded by the prior source receipt. No ordinary E load or match is claimed.

## Current-head typed union variable admission — 2026-12-08

At public head `1a6688a76`, `typed_union_variable_repro.sv` was rerun through
the ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium
24.03-s004 matched all eight rows `1110,1110,1000,1010,xxxx,zzzz,0011,0101`,
including unknown and high-impedance inputs. The parser-shaped union variable
remains admitted. No new union semantics or REAL-BLOCKS transition is claimed.

## Current-head union-port admissions — 2026-12-08

At public head `10c19d2cc`, `typed_port_union_repro.sv`,
`typed_port_union_output_repro.sv`, and `typed_port_union_pkg_repro.sv` were
rerun through the ordinary batch route. Canonical E, Icarus Verilog 13.0, and
Xcelium 24.03-s004 matched all 24 rows. The input union produced
`1000,1101,1100,0010,xxxx,zzzz,0010,0100`; the output union produced
`0001,1101,1001,0001,xxxx,zzzz,1011,1001`; the package union produced
`1101,1101,1111,0011,xxxx,zzzz,1001,0111`. No new union semantics or
REAL-BLOCKS transition is claimed.

## Current-head typed enum port admission — 2026-12-08

At public head `db5331048`, `typed_port_enum_repro.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
matched all eight rows `11,00,11,01,xx,zz,00,11`, including unknown and
high-impedance inputs. The parser-shaped enum port remains admitted under
IEEE 1800-2023 §§6.8 and 6.19. No new enum semantics or REAL-BLOCKS transition
is claimed.

## Current-head typed-port and package-typed-port admissions — 2026-12-08

At public head `b6eb2e3ad`, `typed_port_repro.sv` and
`typed_port_pkg_repro.sv` were rerun through the ordinary batch route.
Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 matched all sixteen
rows. `typed_port_repro` produced
`1100,1011,0101,0000,xxxx,zzzz,0111,1100`; `typed_port_pkg_repro` produced
`0101,0001,0110,0000,xxxx,zzzz,1100,0010`. The parser-shaped typed port
declarations remain admitted under IEEE 1800-2023 §6.8. No new port-type
semantics or REAL-BLOCKS transition is claimed.

## Current-head packed typed-variable and typed-value admissions — 2026-12-08

At public head `4cbe9c22c`, `typed_variable_repro.sv` and
`typed_value_repro.sv` were rerun through the ordinary batch route. Canonical
E, Icarus Verilog 13.0, and Xcelium 24.03-s004 matched all sixteen rows.
`typed_variable_repro` produced
`0111,0001,1001,1111,xxxx,zzzz,0111,1111`; `typed_value_repro` produced
`0110,1010,1001,0010,xxxx,zzzz,0110,1100`. The parser-shaped typed aggregate
declarations remain admitted under IEEE 1800-2023 §§7.2 and 11.8. No new type
semantics or REAL-BLOCKS transition is claimed.

## Current-head unpacked typed-variable always-comb boundary — 2026-12-08

At public head `a0d4eaef8`, `typed_variable_unpacked_repro.sv` was rerun
through the ordinary batch route. Canonical E retained the source-shaped
unpacked aggregate update and refused it as
`9.2.2.2: aggregate always_comb target path is invalid`. Icarus Verilog 13.0
refused the unchanged source with `Unpacked structs not supported`; Xcelium
24.03-s004 produced source-only rows `1100,1011,1110,0010,xxxx,zzzz,0100,1100`.
No ordinary aggregate-path semantics or two-simulator match is claimed.

## Current-head unpacked scalar typed-variable admission — 2026-12-08

At public head `7459eb4d2`, `typed_variable_unpacked_scalar_repro.sv` was
rerun through the ordinary batch route. Canonical E and Xcelium 24.03-s004
matched all eight rows, each `xxxx`, because the source-shaped unpacked
struct member is uninitialized. Icarus Verilog 13.0 retained its expected
`Unpacked structs not supported` frontend refusal. This remains an ordinary
admission with a simulator-specific source limitation, so no two-simulator
match is claimed.

## Current-head nested type-alias boundary — 2026-12-08

At public head `1b845ed62`, `type_alias_nested_repro.sv` was rerun through the
ordinary batch route. Canonical E retained the named
`TypeAliasType:TypeAlias` refusal for the parser-native nested typedef struct.
Icarus Verilog 13.0 refused the unchanged source with `Unpacked structs not
supported`, while Xcelium 24.03-s004 produced source-only rows
`11,10,01,01,xx,zz,00,10`. No ordinary E match or two-simulator match is
claimed.

## Current-head aggregate-member boundaries — 2026-12-08

At public head `54b2e38b1`, `typed_named_value_repro.sv` and
`member_nested_repro.sv` were rerun through the ordinary batch route. Canonical
E retained the named `MemberAccessExpression:aggregate: unknown index`
refusal for both parser-shaped aggregate member paths. Icarus Verilog 13.0
refused both unchanged sources with `Unpacked structs not supported`, while
Xcelium 24.03-s004 produced eight source-only `xxxx` rows for each fixture.
No ordinary aggregate-member semantics or two-simulator match is claimed.

## Current-head typed net admission — 2026-12-08

At public head `6477c06ef`, `typed_unpacked_net.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
matched all eight rows `10000011,10000000,10111101,01111111,xxxxxxxx,
zzzzzzzz,00111000,10100011`, including the unknown and high-impedance input
rows. The parser-shaped typed net declaration remains admitted under IEEE
1800-2023 §6.8. No new type semantics or REAL-BLOCKS transition is claimed.

## Current-head primitive and specify boundaries — 2026-12-08

At public head `456ef6a60`, `primitive_repro.sv` was rerun through the
ordinary batch route. Canonical E and Xcelium 24.03-s004 matched eight rows
`0,0,0,0,x,x,0,1`. Icarus Verilog 13.0 retained its source-level refusal
because the primitive output terminal uses a variable declaration with a
non-default strength. This remains a named simulator frontend boundary under
IEEE 1800-2023 §28, with no two-simulator match claimed.

The same rerun covered `specify_repro.sv`. Canonical E retained the named
`SpecifyBlockSymbol:SpecifyBlock` refusal under IEEE 1800-2023 §30. Icarus
Verilog 13.0 and Xcelium 24.03-s004 agreed on all eight source rows
`0,0,0,1,x,z,0,0`; no ordinary E load or simulator match is claimed while
zero-delay canonical E omits path-delay timing.

## Current-head localparam shift and packed shift-register admissions — 2026-12-08

At public head `aa3270625`, `localparam_shift.sv` was rerun through the
ordinary batch route at E=8 and E=4. Canonical E, Icarus Verilog 13.0, and
Xcelium 24.03-s004 matched all sixteen rows. E=8 produced
`11111110,10001110,10100010,10101100,xxxxxxxx,xxxxxxxx,10101100,00100101`;
E=4 produced `0011,0011,0110,1100,xxxx,xxxx,0111,0000`.

The same rerun covered `packed_shift_register_canonical_e` at N=4 and N=8.
All sixteen rows matched both pinned simulators. N=4 produced
`xxxx,xxx1,xxx1,xx11,xx11,xx11,xx11,x110`; N=8 produced
`xxxxxxxx,xxxxxxx0,xxxxxxx0,xxxxxx00,xxxxxx00,xxxxxx00,xxxxxx00,xxxxx001`.
The rows include the first-cycle unknown register state and the seeded input
sequence. No new shift semantics or REAL-BLOCKS transition is claimed.

## Current-head constant-width conversion admission — 2026-12-08

At public head `be803cee4`, `constant_width_conversion.sv` was rerun through
the ordinary batch route at E=8 and E=4. Canonical E, Icarus Verilog 13.0, and
Xcelium 24.03-s004 matched all sixteen paired rows. E=8 produced
`0,0,0,1,x,x,0,1`; E=4 produced `0,1,1,1,x,x,0,1`. The rows include the
known and x/z inputs from the clean-room receipt. No new conversion semantics
or REAL-BLOCKS transition is claimed.

## Current-head latch casex multi admission — 2026-12-08

At public head `a4561d2c0`, `latch_casex_multi_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
matched all eight paired rows `0101 0010, 0101 0010, 1100 0001, 0110 0101,
0110 0101, 0110 0101, 0000 1101, 1000 1001`, including unknown
enable/selector/data inputs. The source-shaped casex multi-latch remains
admitted. No new latch semantics or REAL-BLOCKS transition is claimed.

## Current-head latch casez multi admission — 2026-12-08

At public head `497bbc706`, `latch_casez_multi_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
matched all eight paired rows `0011 0001, 0011 0001, 0011 0001, 1101 1010, 1101 1010, 1101 1010, 1011 0000, 0110 0101`, including unknown enable/selector/data inputs. The source-shaped casez multi-latch remains admitted. No new latch semantics or REAL-BLOCKS transition is claimed.

## Current-head latch multi-case admission — 2026-12-08

At public head `c9e11c414`, `latch_case_multi_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004
matched all eight paired rows `0101 0111, 0101 0111, xxxx xxxx, 0111 1010, 0111 1010, 0111 1010, 0111 1010, 1111 1101`, including unknown enable/selector/data inputs. The source-shaped multi-case latch remains admitted. No new latch semantics or REAL-BLOCKS transition is claimed.

## Current-head latch triple memory read admission — 2026-12-08

At public head `1d72179d6`, `latch_memory_triple_read_e.sv` was rerun through
the ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 three-output
rows, including unknown enable/index/data inputs. N=2 produced
`xxxx xxxx xxxx, xxxx xxxx 1110, 1110 1110 xxxx, xxxx 1110 1110, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx 1110 1110, 0010 xxxx xxxx`; N=4 produced `xxxx 0011 0011, xxxx xxxx 0011, 0011 xxxx 0011, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx 0001, xxxx 0001 0001`. The source-shaped triple latch memory read remains admitted. No new latch-memory semantics or REAL-BLOCKS transition is claimed.

## Current-head latch dual memory read admission — 2026-12-08

At public head `f15e2e547`, `latch_memory_dual_read_e.sv` was rerun through
the ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 paired
rows, including unknown enable/index/data inputs. N=2 produced
`0000 0000, 0000 0000, xxxx xxxx, 0000 xxxx, xxxx xxxx, xxxx xxxx, xxxx xxxx, xxxx 0001`; N=4 produced seven `xxxx xxxx` rows followed by `1100 xxxx`. The source-shaped dual latch memory read remains admitted. No new latch-memory semantics or REAL-BLOCKS transition is claimed.

## Current-head child triple latch storage boundary — 2026-12-08

At public head `fd7a11ec2`, `latch_child_triple_read_e.sv` was rerun through
the ordinary batch route at N=2 and N=4. Canonical E stops at
`decl 'mem': unpacked array storage outside E (UnpackedDecl:memory)` at both
points. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agree on all source rows. N=2 is
`xxxx xxxx 1101, 0101 0101 xxxx, 1011 1011 1011, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx 0011 0011, xxxx 0011 0011`; N=4 is
`xxxx xxxx xxxx, xxxx xxxx xxxx, 1000 1000 xxxx, 0000 xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx xxxx, xxxx xxxx xxxx`. No ordinary E cycles or paired matches are claimed. The child triple latch read remains behind the canonical unpacked-storage route.

## Current-head latch memory read admission — 2026-12-08

At public head `35fe681f1`, `latch_memory_read_e.sv` was rerun through the
ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 rows.
N=2 produced `xxxx,xxxx,1110,xxxx,xxxx,xxxx,1000,xxxx`; N=4 produced eight
`xxxx` rows, including unknown enable/index/data inputs. The source-shaped
latch memory read remains admitted. No new latch-memory semantics or
REAL-BLOCKS transition is claimed.

## Current-head child triple memory storage boundary — 2026-12-08

At public head `898e29310`, `memory_child_triple_read_e.sv` was rerun through
the ordinary batch route at N=2 and N=4. Canonical E stops at
`decl 'mem': unpacked array storage outside E (UnpackedDecl:memory)` at both
points. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agree on all source rows. N=2 is
`0001 0001 0001, 0010 0010 0010, 0010 0001 0001, 0010 0001 0010, xxxx xxxx xxxx, xxxx xxxx xxxx, 0010 0010 0001, 0001 0010 0001`; N=4 is
`0010 0011 0001, 0010 0011 0100, 0011 0011 0011, 0001 0011 0001, xxxx xxxx xxxx, xxxx xxxx xxxx, 0010 0001 0010, 0011 0001 0010`. No ordinary E cycles or paired matches are claimed. The child triple read remains behind the canonical unpacked-storage route.

## Current-head triple dynamic memory read admission — 2026-12-08

At public head `97c4940b1`, `memory_triple_dynamic_read_e.sv` was rerun
through the ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog
13.0 (`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16
three-output rows, including unknown index/data inputs. N=2 produced
`0001 0010 0001, 0001 0010 0010, 0001 0001 0010, 0001 0001 0001, xxxx xxxx xxxx, xxxx xxxx xxxx, 0010 0001 0001, 0010 0001 0010`; N=4 produced `0001 0011 0001, 0010 0011 0011, 0011 0010 0100, 0011 0001 0011, xxxx xxxx xxxx, xxxx xxxx xxxx, 0001 0001 0100, 0011 0010 0011`. The source-shaped triple dynamic memory read remains admitted. No new memory semantics or REAL-BLOCKS transition is claimed.

## Current-head dual dynamic memory read admission — 2026-12-08

At public head `d5c674f54`, `memory_dual_dynamic_read_e.sv` was rerun through
the ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 rows,
including unknown index/data inputs. N=2 produced paired rows
`0010 0010, 0010 0001, 0001 0010, 0010 0010, xxxx xxxx, xxxx xxxx, 0010 0001, 0001 0010`; N=4 produced `0010 0011, 0011 0100, 0011 0010, 0011 0100, xxxx xxxx, xxxx xxxx, 0010 0100, 0011 0100`. The source-shaped dual dynamic memory read remains admitted. No new memory semantics or REAL-BLOCKS transition is claimed.

## Current-head dynamic memory read admission — 2026-12-08

At public head `cd28863eb`, `memory_dynamic_read_e.sv` was rerun through the
ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 rows.
N=2 produced `0001,0001,0010,0001,xxxx,xxxx,0001,0010`; N=4 produced
`0100,0001,0001,0011,xxxx,xxxx,0011,0001`, including unknown index/data
inputs. The source-shaped dynamic memory read in the edge process remains
admitted. No new memory semantics or REAL-BLOCKS transition is claimed.

## Current-head register-file edge admission — 2026-12-08

At public head `dd7a103c4`, `register_file_edge_e.sv` was rerun through the
ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 rows.
N=2 produced `0000,1100,1100,0000,xxxx,xxxx,0000,0000`; N=4 produced
`0000,0000,0000,0000,xxxx,xxxx,0000,0000`, including unknown reset/data
inputs. The source-shaped register-file edge process remains admitted. No new
edge-storage semantics or REAL-BLOCKS transition is claimed.

## Current-head multi-case asynchronous edge admission — 2026-12-08

At public head `308b7df95`, `edge_case_multi_async_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0000 0000, xxxx xxxx, xxxx xxxx, xxxx xxxx, xxxx xxxx, xxxx xxxx, xxxx xxxx, 1011 0000`, including asynchronous reset and unknown selector/data inputs. The multi-case asynchronous edge process remains admitted. No new case or edge semantics or REAL-BLOCKS transition is claimed.

## Current-head multi-output asynchronous edge admission — 2026-12-08

At public head `f99f05ce6`, `edge_multi_output_async_e.sv` was rerun through
the ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0000 0000 0, 0001 1101 1, 0001 1101 1, 0001 1101 0, 0001 1101 0, 0001 1101 0, 0001 1101 0, 0001 1101 0`, including asynchronous reset and data inputs. The multi-output asynchronous edge process remains admitted. No new edge semantics or REAL-BLOCKS transition is claimed.

## Current-head multi-output synchronous edge admission — 2026-12-08

At public head `c4ae4c83f`, `edge_multi_output_sync_e.sv` was rerun through
the ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`xxxx xxxx x, xxxx 1100 1, xxxx 1100 1, xxxx 0111 1, xxxx 0111 1, xxxx 0111 1, xxxx 0111 1, 0000 0000 0`, including unknown synchronous reset and data inputs. The multi-output synchronous edge process remains admitted. No new edge semantics or REAL-BLOCKS transition is claimed.

## Current-head edge synchronous casex admission — 2026-12-08

At public head `387c8c536`, `edge_casex_sync_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`xxxx,0000,0000,0000,0000,0000,0000,0000`, including unknown synchronous
reset and selector/data inputs. The source-shaped casex in the synchronous
edge process remains admitted. No new case or edge semantics or REAL-BLOCKS
transition is claimed.

## Current-head edge synchronous casez admission — 2026-12-08

At public head `d6351da84`, `edge_casez_sync_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`xxxx,0000,0000,0000,0000,0000,0000,1010`, including unknown synchronous
reset and selector/data inputs. The source-shaped casez in the synchronous
edge process remains admitted. No new case or edge semantics or REAL-BLOCKS
transition is claimed.

## Current-head edge synchronous case admission — 2026-12-07

At public head `faacd1c02`, `edge_case_sync_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`xxxx,1000,1000,xxxx,xxxx,xxxx,xxxx,xxxx`, including unknown synchronous
reset and selector/data inputs. The source-shaped case in the synchronous edge
process remains admitted. No new case or edge semantics or REAL-BLOCKS
transition is claimed.

## Current-head edge case reset admission — 2026-12-07

At public head `a5c606edd`, `edge_case_reset_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0000,xxxx,xxxx,1111,xxxx,xxxx,xxxx,xxxx`, including reset and unknown
selector/data inputs. The source-shaped case in the asynchronously reset edge
process remains admitted. No new case or edge semantics or REAL-BLOCKS
transition is claimed.

## Current-head edge casex reset admission — 2026-12-07

At public head `88d20991c`, `edge_casex_reset_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0000,xxxx,xxxx,xxxx,xxxx,xxxx,xxxx,0110`, including reset and unknown
selector/data inputs. The source-shaped `casex` in the asynchronously reset
edge process remains admitted. No new case or edge semantics or REAL-BLOCKS
transition is claimed.

## Current-head latch casex admission — 2026-12-07

At public head `99655c782`, `latch_casex_e.sv` was rerun through the ordinary
batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0100,1110,1110,1100,1100,1100,0000,0000`. The source-shaped `casex` in the
latch process remains admitted. No new case or latch semantics or
REAL-BLOCKS transition is claimed.

## Current-head latch casez admission — 2026-12-07

At public head `340075f54`, `latch_casez_e.sv` was rerun through the ordinary
batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`1101,1101,0010,0010,0010,0010,0010,xxxx`, including the unknown final data
row. The source-shaped `casez` in the latch process remains admitted. No new
case or latch semantics or REAL-BLOCKS transition is claimed.

## Current-head edge casez reset admission — 2026-12-07

At public head `99655c782`, `edge_casez_reset_e.sv` was rerun through the
ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`0000,1110,1110,1000,xxxx,xxxx,xxxx,1000`, including reset and unknown
selector/data inputs. The source-shaped `casez` in the asynchronously reset
edge process remains admitted under IEEE 1800-2023 §§9.4.2 and 12.5.4. No new
case or edge semantics or REAL-BLOCKS transition is claimed.

## Current-head static local combinational admission — 2026-12-07

At public head `b6dfd057d`, `proc_local_static_comb_e.sv` was rerun through
the ordinary batch route. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`1010,1010,0001,1110,xxxx,zzzz,1011,0010`, including unknown and high-
impedance inputs. The source-shaped static local in the combinational process
remains admitted. No new local-storage semantics or REAL-BLOCKS transition is
claimed.

## Current-head packed arbiter loop boundaries — 2026-12-07

At public head `72d3bb941`, `arbiter_packed_loop_unsigned_e.sv` was rerun
through the ordinary batch route at N=2 and N=4. The current route does not
produce ordinary E cycles at either point. N=2 stops at
`Resize:target-narrower-than-expression`; N=4 stops at the named
`ForLoopStatement: int32 range` boundary because the loop-header evaluators
disagree outside the 32-bit `int` range under IEEE 1800-2023 §§5.7.1 and 6.11.
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree
on the eight source rows at each point. N=2 is
`11,11,11,00,xx,xz,11,11`; N=4 is
`1000,1100,1111,1111,xxxx,xxxz,1100,0000`. No ordinary E value or paired
match is claimed. This current-head boundary supersedes the older admission
receipt for this fixture.

## Current-head child arbiter loop storage boundary — 2026-12-07

At public head `85e95a1c3`, `arbiter_child_unpacked_loop_e.sv` reaches the
canonical storage boundary `decl 'data_i': unpacked array storage outside E
(UnpackedDecl:memory)` before execution. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree on the eight source
rows `1000,0001,1110,1101,0000,0000,0000,1011`. No ordinary E cycle or
two-route match is claimed. The older admission receipt is superseded by this
current-head storage result, so the loop itself remains unclassified behind
the canonical unpacked-storage route.

## Current-head edge local loop admission — 2026-12-07

At public head `e48782083`, `edge_local_loop_e.sv` was rerun through the
ordinary batch route at N=2 and N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all 16 rows.
N=2 produced `0000,1111,1111,0100,xxxx,xxxx,xxxx,0100`; N=4 produced
`0000,1001,1001,0111,xxxx,xxxx,xxxx,1111`. The edge-process local loop
remains admitted with its parser-shaped body and x/z startup rows. No new loop
semantics or REAL-BLOCKS transition is claimed.

## Current-head unpacked arbiter loop admission — 2026-12-07

At public head `ca8f1215e`, `arbiter_unpacked_loop_e.sv` was rerun through
the ordinary batch route at N=4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 matched all eight rows
`1100,1100,1001,0010,0000,0000,0000,0000`, including the seeded source
stimulus. The unpacked arbitration loop remains admitted by the existing
source-shaped loop path. No new loop semantics or REAL-BLOCKS transition is
claimed.

## Current-head combinational arbiter loop admission — 2026-12-08

At public head `3167af904`, `arbiter_loop_comb_e.sv` was rerun at N=4.
Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 matched all eight
rows `0000,0111,0101,1101,0000,0000,1010,1100`.
No new loop semantics or REAL-BLOCKS transition is claimed.

## Current-head latch for-loop admission — 2026-12-08

At public head `164ab0be0`, `latch_for_e.sv` was rerun at N=2 and N=4.
Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 matched all 16
ordinary/source rows. N=2 produced `xxxx,xxxx,0000,0000,0000,0000,0000,0000`
and N=4 produced eight `0000` rows. No new latch-loop semantics or
REAL-BLOCKS transition is claimed.

## Current-head combinational for-loop admission — 2026-12-08

At public head `d8db57ea3`, `comb_for_loop_e.sv` was rerun at N=2 and N=4.
Canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 matched all 16
ordinary/source rows. The N=2 rows are `0010` and the N=4 rows are `0100`.
No new loop semantics or REAL-BLOCKS transition is claimed.

This inventory covers the 51 source fixtures in the current clean-room wall
drop. The parser boundary used for the measurements is pyslang 11.0.0 in
`LanguageVersion.v1800_2023`, corresponding to IEEE 1800-2023. Include search
roots are derived from each source-file list and passed as explicit `-I`
arguments to the approved Slang extractor. No source text is reparsed by a
second frontend.

`WALL-FIXTURES 38 known 13 new` counts source fixtures. A fixture is **known**
when its construct family already has a row in the current wall table. A
fixture is **NEW** when it needs a new family row. The listed receipt files
remain the measurement source. This inventory does not claim a new ordinary
load, run, or simulator result.

## Known families

| current wall-table row | fixtures in the drop |
|---|---|
| constant-evaluation and explicit conversion | `cast_constant.sv`, `current_0241/constant_function_decl.sv`, `current_0241/explicit_conversion.sv`, `current_0241/generate_parameter.sv`, `current_0241/initial_conversion.sv`, `current_0241/unbased_literal.sv`, `generate_chain.sv`, `second_layer/generate_guard_expr.sv`, `second_layer/memory_operand_cast.sv`, `second_layer/untyped_width.sv`, `second_layer/width_cast.sv`, `string_generate_guard.sv` |
| child-instance hierarchy | `current_0241/child_hierarchy.sv`, `current_0241/unknown_child.sv`, `recursive_hierarchy.sv` |
| scheduler and event ordering | `current_0241/multiple_write.sv`, `current_0241/schedule_preemptive.sv`, `current_0241/time_zero.sv`, `multiwrite.sv`, `schedule_race.sv`, `time_zero.sv` |
| packed members, selects, and memory rank | `current_0241/initial_partselect.sv`, `packed_chain.sv`, `second_layer/member_index.sv`, `second_layer/member_range.sv`, `second_layer/nested_memory.sv`, `second_layer/packed_chain.sv`, `second_layer/partsel_base.sv` |
| procedural assignment and function calls | `second_layer/assignment_pattern.sv`, `second_layer/assignment_target.sv`, `second_layer/call_expression.sv`, `second_layer/continuous_assign.sv`, `second_layer/dynamic_range.sv`, `second_layer/function_local_target.sv`, `second_layer/user_function.sv`, `user_function.sv` |
| mixed combinational/clocked process and self-read | `second_layer/comb_clocked_localparam/fixture.sv`, `second_layer/self_read.sv` |

## New families, planned as grouped slices

| new family | fixtures | plan |
|---|---|---|
| zero-width explicit cast | `cast_w0.sv` | retain the parser's non-positive-width diagnostic and add the legal-width boundary rows together with the existing cast family; the zero-width source is a negative oracle receipt because both simulators reject it |
| constant-expression reduction | `current_0241/constant_reduction.sv` | add reduction operators in constant contexts with 0/1/x/z operands and parameter widths |
| frontend division expression | `current_0241/division_expression.sv` | admit or refuse division in the frontend compilation path with §11.4.3 rows, then cover remainder and shift in the same slice |
| INT-class range and loop-boundary arithmetic | `current_0241/int32_boundary_loop.sv`, `current_0241/int32_range.sv`, `int32_range.sv` | use one width-aware evaluator boundary for §6.11 and §6.20, with values just inside and outside the signed 32-bit range |
| aggregate/default expression ingestion | `current_0241/invalid_default.sv` | retain the parser node and give the constant-context loader a named refusal or exact aggregate semantics under §10.9 |
| ordinary parameter binding | `current_0241/unbound_parameter.sv`, `string_width_param.sv` | bind ordinary integer and string parameters through packed declarations and generate guards, with two parameter points and x/z source rows |
| non-integer localparam structural admission | `second_layer/loader_nonint_localparam.sv`, `second_layer/structural_nonint_localparam.sv` | keep the structural route's named v1 boundary or admit the parser-native localparam node as one family |
| stale package-width metadata | `second_layer/loader_unresolved_identifier.sv`, `second_layer/loader_unresolved_package_width.sv` | make envelope metadata and package-qualified width resolution agree, with a stale-envelope refusal test retained |

The next implementation slice is the grouped constant-expression family. The
loader metadata and structural-localparam rows follow it. Scheduler, hierarchy,
function, and member/storage rows are already represented in the wall table and
are not duplicated as separate one-fixture tasks.

## Current-head classification confirmation — 2026-12-07

The clean-room drop remains 51 source fixtures at public head `46daab11f`.
The inventory still partitions them into 38 known fixtures and 13 fixtures in
the eight grouped new families above. The new batch adds no unclassified wall
family and no semantic implementation request. Its simulation receipts remain
sidecar evidence only, so no load, run, or simulator result is claimed here.

## Current-head grouped constant-expression census — 2026-12-07

At public head `55a591c52`, the approved extractor and ordinary-route census
returned zero refusals for `current_0241/constant_reduction.sv`,
`current_0241/division_expression.sv`, `current_0241/int32_range.sv`,
`current_0241/int32_boundary_loop.sv`, `current_0241/invalid_default.sv`,
and `current_0241/unbased_literal.sv`. The grouped family retains the
existing simulator rows recorded above. This census changes no semantics and
does not claim a new ordinary load or simulator result.

## Current-head ordinary-parameter classification — 2026-12-07

The two proposed ordinary-parameter fixtures were extracted at public head
`555b7b823`. Both stop at the existing parser boundary
`Syntax:StringLiteralExpression` on the default string parameter value
`"on"`. They therefore do not isolate a new parameter-binding loader family
at the ordinary route. Their simulator receipts remain evidence for the
existing string-literal and parameter-dependent declaration boundaries.

## Current-head non-integer-localparam classification — 2026-12-07

At public head `555b7b823`, both `second_layer/loader_nonint_localparam.sv`
and `second_layer/structural_nonint_localparam.sv` extract and pass the
ordinary-route census without a refusal. Their existing wall is the separate
`sv_structure` v1 structural boundary for non-integer localparams. The pair is
therefore one existing structural family, with no ordinary loader change
claimed by this census.

## Current-head stale package-width classification — 2026-12-07

At public head `ca0d5ef10`, both package-qualified typedef-width fixtures
extract and pass the ordinary-route census without refusal. The recorded
`Syntax:Identifier:unresolved` diagnostic belongs to the intentionally stale
sidecar metadata variant, not the current parser envelope. This remains a
loader cross-check/refinement family with a retained stale-envelope refusal,
and no current ordinary-route implementation change is claimed.

## Current-head aggregate/default classification — 2026-12-07

At public head `81128bf4f`, `current_0241/invalid_default.sv` extracts and
passes the ordinary-route census without refusal. The prior
`InvalidExpression` diagnostic was tied to the older envelope/default
cross-check. This remains the aggregate/default-expression family under
§10.9, with no ordinary-route implementation change claimed by the current
envelope.

## Constant-expression family measurement

## Current-head nested aggregate-port boundary — 2026-12-07

At public head `0aa0c7642`, `typed_named_nested_repro.sv` was rerun through
the ordinary batch route. Canonical E returned eight ordinary rows while its
source-shaped aggregate port remained outside the scalar comparison path.
Icarus Verilog 13.0 refused the unchanged unpacked-struct source, and Xcelium
24.03-s004 refused the generated scalar testbench connection as an incompatible
packed-array port. No simulator value or two-simulator match is claimed.

On 2026-12-05, the nine constant-expression sources were re-extracted with
pyslang 11.0.0 under IEEE 1800-2023 and passed through
`harness/sv/refusal_census.py` and a temporary canonical-E step probe. The
ordinary route instantiated and stepped `constant_reduction.sv`,
`division_expression.sv`, `explicit_conversion.sv`, `initial_conversion.sv`,
`unbased_literal.sv`, and `int32_range.sv`. Their ordinary rows matched the
pinned simulator rows where the simulator run terminated.

| fixture | ordinary route | Icarus 13.0 | Xcelium 24.03-s004 |
|---|---|---|---|
| `constant_reduction.sv` | step `y=1` | `ROW 1` | `ROW 1` |
| `division_expression.sv` | steps `00000100`, `xxxxxxxx`, `xxxxxxxx`, `xxxxxxxx` | same four rows | same four rows |
| `explicit_conversion.sv` | steps `00001000`, `xxxxxxxx`, `xxxxxxxx` | same three rows | same three rows |
| `initial_conversion.sv` | step `00000111` | `00000111` | `00000111` |
| `unbased_literal.sv` | step `0000` | `0000` | `0000` |
| `int32_range.sv` | step `110000000000000000000000000000000` | same row | same row |
| `int32_boundary_loop.sv` | named `ForLoopStatement:int32 range` refusal | runtime timeout after 8 s | runtime timeout after 30 s |
| `cast_constant.sv` | `ConversionExpression:Explicit` constant-context refusal | `00001000`, `xxxxxxxx`, `xxxxxxxx` | no terminating rerun claimed |
| `generate_chain.sv` | package-scoped constant-function parameter refusal | `0`, `1`, `x`, `z` | no terminating rerun claimed |

The reduction, division, and explicit-cast rows therefore have no current
ordinary loader wall. The remaining refusals are named boundaries. The
INT-boundary source is simulator-accepted but does not terminate under the
source's signed 32-bit increment, so it remains a negative runtime receipt.
The cast and generate-chain simulator rows are retained as Icarus-only current
reruns because the pinned Xcelium invocations did not terminate. No Xcelium
value is inferred from the Icarus output.

## Parameter binding and loader metadata measurement

The next grouped pass used fresh envelopes from the same approved extractor.
`invalid_default.sv`, both non-integer-localparam sources, and both
package-qualified-width sources have no refusal in the fresh ordinary census.
The two package-width receipts describe a separate intentionally stale
sidecar, so this pass does not treat the fresh-envelope result as a rerun of
that stale-sidecar failure. The string-parameter fixtures retain the named
ordinary refusal `unbound parameter 'MODE'` at the default point.

| fixture family | ordinary result | Icarus 13.0 | Xcelium 24.03-s004 |
|---|---|---|---|
| `unbound_parameter.sv` | `decl 'y': unbound parameter 'MODE'`; generate guard also refuses | `00`, `01`, `0x`, `0z` | `z0`, `z1`, `zx`, `zz` |
| `string_width_param.sv` | same `MODE` refusal | `00`, `01`, `0x`, `0z` | `00`, `01`, `0x`, `0z` |
| `string_generate_guard.sv` | `generate if: unbound parameter 'MODE'` | `00`, `10`, `x0`, `z0` | `00`, `10`, `x0`, `z0` |
| `invalid_default.sv` | no ordinary refusal in the fresh envelope | `1111` | `1111` |
| `loader_nonint_localparam.sv` | no ordinary refusal; structural v1 refusal remains the recorded boundary | `0`, `1`, `x`, `x` | `0`, `1`, `x`, `x` |
| `structural_nonint_localparam.sv` | no ordinary refusal; structural v1 refusal remains the recorded boundary | `0`, `1`, `x`, `x` | `0`, `1`, `x`, `x` |
| `loader_unresolved_identifier.sv` | no refusal with a fresh resolved envelope | `0`, all-ones, all-x, all-z (17 bits) | same four rows |
| `loader_unresolved_package_width.sv` | no refusal with a fresh resolved envelope | `0`, all-ones, all-x, all-z (17 bits) | same four rows |

The `unbound_parameter.sv` result is a simulator disagreement. Icarus leaves
the unused high output bit as zero after the connection, while Xcelium leaves
it as high impedance. It was sent to the general SV lane, and no string
parameter semantics will be selected from one simulator. The remaining
terminating rows agree between the pinned simulators.

## Zero-width cast boundary

The current-head rerun of `cast_w0.sv` is a parser-level refusal under
IEEE 1800-2023 §6.24.1. The approved extractor reports `value must be
positive` for the zero-width static cast and produces no envelope. Icarus
Verilog 13.0 rejects elaboration with `Cast size expression must be constant
and greater than zero`. Xcelium 24.03-s004 rejects elaboration with
`Target width in static cast is non-positive (0)`. This is a negative receipt
for an illegal source, not a simulator disagreement and not a candidate for
ordinary-route admission.

## Arithmetic frontend reconciliation

The current public-head ordinary batch reran the existing
`constant_width_conversion.sv` control at `E=8` and `E=4`. The approved
extractor and canonical E admit both parameter points. Each point has eight
source cycles, and the ordinary route matched Icarus Verilog 13.0 and Xcelium
24.03-s004 on every cycle, including x/z inputs. The E=8 output rows are
`0,0,0,1,x,x,0,1`. The E=4 rows are `0,1,1,1,x,x,0,1`.

Together with the `division_expression.sv` four-state rows recorded above,
this closes the new arithmetic fixture measurement as a current admission
receipt. No division or width-conversion refusal remains on these clean-room
shapes. Source-shaped remainder, shift, and wider arithmetic variants remain
covered by existing arithmetic wall rows and are not reclassified from this
control.

## Structural localparam boundary

The fresh envelope for `loader_nonint_localparam.sv` reaches the ordinary
canonical-E route and its parameter environment binds
`SWITCH_VALUE = (1, width 1, unsigned)`. The separate `sv_structure` summary
returns the exact v1 refusal
`localparam `SWITCH_VALUE`: only `int`/`integer` (32-bit signed) or fixed
packed localparams with literal bounds are in the v1 fragment`.
Icarus Verilog 13.0 and Xcelium 24.03-s004 both match the four source rows
`0,1,x,x` for inputs `0,1,x,z`.

The companion `structural_nonint_localparam.sv` also has a legal simulator
trace `0,1,x,x`, but its current structural first wall is the independent
procedural `always_comb` boundary. It is retained as evidence for the same
clean-room drop and is not attributed to the localparam gate.

## Package-qualified width metadata boundary

The fresh envelopes for `loader_unresolved_identifier.sv` and
`loader_unresolved_package_width.sv` resolve the package-qualified typedef
width to 17 bits. The ordinary loader census reports no refusal for either
fresh envelope. Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on the four
identity rows `0`, all ones, all x, and all z at that width.

The accompanying clean-room receipts deliberately retain a stale symbolic
sidecar whose width expression is marked `Syntax:Identifier:unresolved`.
That sidecar is refused by `load_design_sv2` during `PDesign.crossCheck` with
the named resolved-metadata differential. This is a loader refinement check,
not a source-language refusal. The stale-sidecar result is recorded from the
provided receipt and is kept distinct from the fresh-envelope admission.

## Recursive child hierarchy and unpacked-port wall

At the current public head, the approved extractor retains the recursive
`reduce_cell` child, generated child instances, and the unpacked input port in
`recursive_hierarchy.sv`. The ordinary canonical-E census stops at
`decl 'a': unpacked array storage outside E (UnpackedDecl:memory)`.

The source itself is accepted by both pinned simulators. Icarus Verilog 13.0
and Xcelium 24.03-s004 match the same eight rows for `N=8`, `W=4`, including
unknown and high-impedance inputs: `f 8`, `0 0`, `e e`, `x X`, `x X`, `1 c`,
`x X`, `1 0`. The receipt establishes the hierarchy wall behind the
unpacked-port storage boundary and claims no ordinary load or E run.

## Child-port hierarchy current-head remeasurement

The older `child_hierarchy.sv` receipt reported a child-port metadata refusal.
At the current public head, a fresh approved envelope has no ordinary census
refusal. Canonical E instantiates three processes and maps input `a=0` to
`y=0`. Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on eight source rows
for `a = 0, 1, x, z, 0, 1, x, z`, with outputs `0, 1, x, z, 0, 1, x, z`.
This current-head admission supersedes the older child-port refusal without
changing recursive or unpacked-storage semantics.

## Package-array constant-function current-head wall — 2026-12-14

The approved symbolic envelope for `const_fn_pkg_array_signal.sv` still reaches
the exact canonical-E refusal
`localparam 'P_OK': constant function 'all_aligned': signal 'P_TBL' in a
constant context`. The package packed-struct array remains source-shaped; no
alternate constant evaluator is selected.

Icarus Verilog 13.0 does not implement this typed package-member lookup and
aborts during compilation, so no Icarus value is claimed. Xcelium 24.03-s004
accepts the source and reports the five source rows `0000`, `1010`, `1111`,
`xxxx`, and `xxxx` for the output. These are source-oracle rows only because
canonical E refuses during loader elaboration.

## Generated-array multiple-write current-head remeasurement — 2026-12-14

The approved symbolic envelope for `event_multiple_write.sv` now loads through
`load_design_sv2` without the older `Event:multiple-write` refusal. The
per-generate-iteration `always_ff` blocks and source-shaped array targets are
retained in the envelope. This reclassifies the former loader wall as admitted
ingestion; no scheduling or runtime result is claimed by this receipt.

## Arithmetic and hierarchy wall remeasurement — 2026-12-14

The approved-parser envelopes for `division_expression.sv`,
`child_hierarchy.sv`, and `recursive_hierarchy.sv` were rerun together through
the ordinary `load_design_sv2` route. The division expression and child-module
hierarchy now load without a census refusal. The recursive hierarchy also
retains its recursive child and generated instances, then reaches the existing
`decl 'a': unpacked array storage outside E (UnpackedDecl:memory)` boundary.

This remeasurement supersedes the older division and child-port refusal
receipts, while preserving the recursive hierarchy's unpacked-storage wall.
No new arithmetic or recursive-storage semantics is claimed by this receipt.

## Generate-for localparam current-head remeasurement — 2026-12-14

The approved symbolic envelope for `onehot_generate_localparam.sv` now loads
through `load_design_sv2` without the former
`GenerateFor: LocalParam: unknown generate member kind "LocalParam"` refusal.
The source-shaped localparam remains inside the generate-for body, as allowed
by IEEE 1800-2023 §27.4; this result is a current-head ingestion admission,
not a lowering or a new generate semantics claim.

## Generate-if function guard current-head remeasurement — 2026-12-14

The approved symbolic envelope for `gen_if_guard_fn_op.sv` now loads through
`load_design_sv2` without the former `generate if: function call under generate
guard operator` refusal. The parser-native constant-function call and unary
operator remain source-shaped in the envelope; this is an ingestion admission
only and claims no new generate-if execution semantics.

## Package-array constant-function current-head admission — 2026-12-14

The approved symbolic envelope for `const_fn_pkg_array_signal.sv` now loads on
canonical E. The package packed-array element read is retained as a
`PackageAggValue` view for the constant-function loop (§§11.2.1, 13.4.3), and
`P_OK` evaluates to true without introducing a second evaluator. The checked
canonical rows for the neutral fixture are `0000`, `1111`, `xxxx`, and `zzzz`.

Icarus Verilog 13.0 still aborts on typed packed-array package parameters, so
no Icarus oracle value is claimed for this source. Xcelium 24.03-s004 accepts
the source; its rows agree with the canonical rows above.

## Child-module lookup current-head remeasurement

The older `unknown_child.sv` receipt reported an `UnknownModule` wall. A fresh
current-head envelope now has no ordinary census refusal. Canonical E
instantiates three processes and produces `y=1` after the input action
`a=1`. Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on the four source
rows `a=0,1,x,z`, with outputs `0,1,x,z`.

This reclassifies the clean-room child-module lookup shape as admitted. It
does not claim recursive hierarchy or unpacked-memory admission.

## Packed-array member chain current-head remeasurement

The fresh `packed_chain.sv` envelope has no ordinary census refusal. Canonical
E instantiates one initial process, and its initial state reads `bit_out = x`
because the input port is uninitialized when the source-shaped `initial`
statement executes. Icarus Verilog 13.0 and Xcelium 24.03-s004 both accept the
source and produce `x` for every tested startup/input row, including 0, 1, x,
z, and mixed four-state patterns. This current-head admission supersedes the
older packed-array-chain initial-state refusal while retaining the source's
time-zero read behavior.

## Packed member index and range current-head remeasurement

Fresh envelopes for `clean_member_index.sv` and `clean_member_range.sv` have no
ordinary census refusals. Each canonical-E design instantiates one initial
process. The index fixture writes `r.bits[1]` and reads the independent
uninitialized `r.bits[0]`, producing `x`. The range fixture writes
`r.word[3:0] = 0` and reads `r.word[0]`, producing `0`. Icarus Verilog 13.0
and Xcelium 24.03-s004 agree on both source-shaped rows. This closes the
current packed member index/range admission measurement while retaining
four-state startup behavior.

## Second-layer member and width current-head measurement

At public head `1d3a2ae0f` on 2026-12-06, a fresh ordinary-route batch
remeasured six second-layer fixtures with pyslang 11.0.0 and
`LanguageVersion.v1800_2023`. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agreed on every source
row. The batch used the source-shaped nodes directly and did not reinterpret
the source text.

| fixture | ordinary route | source rows from both simulators |
|---|---|---|
| `memory_operand_cast.sv` | refuses `ConversionExpression:width` | eight `xxxxxxxx` rows |
| `nested_memory.sv` | refuses `unsupported expression 'ArraySel'` | eight `x` rows |
| `partsel_base.sv` | runs eight cycles | eight `x` rows, matching E |
| `dynamic_range.sv` | runs eight cycles | eight `xxxx` rows, matching E |
| `untyped_width.sv` | runs eight cycles | eight `11111111` rows, matching E |
| `width_cast.sv` | refuses `unsupported expression 'ConversionExpression:Explicit'` | `10011110`, `01001101`, `01011010`, `01100101`, `xxxxxxxx`, `zzzzzzzz`, `11101011`, `11010111` |

The `memory_operand_cast.sv` and `width_cast.sv` results supersede the
older preview receipts that reported admission. The current refusals remain
named loader walls. The indexed part-select and untyped-width shapes are
current ordinary-route admissions. The nested-memory refusal is the
parser-shaped `ArraySel` boundary under IEEE 1800-2023 §7.4, while the
part-select and width rows exercise §§5.7.1, 6.24.1, and 11.5.1.

## Procedural assignment and continuous-driver current-head measurement

At the same public head, a fresh ordinary batch measured four related
second-layer fixtures. The pinned versions were Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004.

| fixture | ordinary route | simulator rows |
|---|---|---|
| `assignment_pattern.sv` | eight ordinary cycles | both simulators `00010010` on all eight rows, matching E |
| `continuous_assign.sv` | eight ordinary cycles | both simulators and E `0011`, `1001`, `1001`, `1100`, `xxxx`, `xxzz`, `0011`, `0110` |
| `assignment_target.sv` | named refusal `AssignmentExpression:target` under §§11.5.1 and 10.3 | Icarus `00011100`, `10000000`, `10000000`, `00001010`, `00000000`, `00000000`, `00110000`, `00011000`; Xcelium `00011100`, `00000000`, `00000000`, `00001010`, `00000000`, `00000000`, `00110000`, `00011000` |
| `self_read.sv` | named `AlwaysComb:self-read` refusal under §9.2.2.2.1 | Icarus `0`, `0`, `0`, `1`, `0`, `x`, `z`, `0`; Xcelium `x`, `x`, `0`, `1`, `0`, `x`, `z`, `0` |

The two disagreement rows are retained as oracle disagreements. No simulator
was selected as the meaning for either dynamic assignment target or
always-comb self-read. The source rows for both disagreements were accepted
by both pinned simulators, while canonical E stays refused at the named
boundaries.

## Parameterized generate and clocked localparam current-head measurement

The parameterized second-layer shapes were then rerun at public head
`1d3a2ae0f` with fresh envelopes. The ordinary route admitted both points of
each fixture. Pinned Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agreed with canonical E
on all rows.

| fixture and point | eight ordinary/E rows |
|---|---|
| `generate_guard_expr.sv`, `WIDTH=1` | `0, 0, 0, 0, 0, 0, 0, 0` |
| `generate_guard_expr.sv`, `WIDTH=2` | `1, 0, 0, 0, x, z, 0, 1` |
| `comb_clocked_localparam/fixture.sv`, `W=4` | `xxxx, 1101, 1101, 0011, 0011, 0011, 0011, 0110` |
| `comb_clocked_localparam/fixture.sv`, `W=8` | `xxxxxxxx, 01111010, 01111010, 00000000, 00000000, 00000000, 00000000, 10000100` |

These rows cover parameter binding at two widths and retain the source-shaped
generate guard and clocked process. No parameter point is unrolled into a
second construct.

## Procedural user-function current-head measurement

The remaining clean-room procedural-call shapes were rerun at public head
`da93b2490` with fresh envelopes. The ordinary route admitted all three
fixtures. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agreed with canonical E on all eight rows of each source.

| fixture | eight ordinary/E rows |
|---|---|
| `user_function.sv` | `00000100` on every row |
| `function_local_target.sv` | `1` on every row |
| `call_expression.sv` | `0011` on every row |

The automatic function bodies, their local assignment target, and the
source-shaped call expressions therefore have no current loader wall for
these scalar clean-room shapes. The rows exercise IEEE 1800-2023 §§10.4 and
13.4 without inlining the function into a different source construct.

## Implicit event-control current-head admission

The clean-room `signal_event_control.sv` shape now runs on the ordinary route
at public head `3b4c57dbb`. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 agree on eight rows
`0`, `1`, `1`, `1`, `x`, `z`, `1`, `1`. The source-shaped `always_ff @(clk)`
process is retained, and no edge-specific lowering is introduced. This
current-head admission supersedes the older `Clock:implicit` run refusal for
this single-signal shape.

## Implicit-clock current-head admission

The companion clean-room `implicit_clock_event.sv` shape also now runs on the
ordinary route at public head `0b427fad4`. Canonical E, Icarus Verilog 13.0,
and Xcelium 24.03-s004 agree on eight rows `0`, `0`, `0`, `1`, `x`, `z`, `1`,
`0`. This is the same single-signal implicit event-control shape with the
original net/reg declarations. The current receipt supersedes its older
`Clock:implicit` run refusal without adding edge-specific lowering.

## Signal-dependent declaration initializer boundary

The clean-room `darkriscv_nonliteral_initializer.sv` shape remains a named
ordinary refusal at public head `06250e124`. Its initializer reads input `a`
when static declaration initialization occurs. Canonical E reports
`decl 't': non-literal initializer outside E`, preserving the IEEE 1800-2023
§§4.7 and 6.8 time-zero ordering choice. Icarus Verilog 13.0 and Xcelium
24.03-s004 both accept the unchanged source and agree on its eight recorded
`0x` rows. No E/oracle match is claimed because the open ordering is not
resolved by either simulator trace.

## Implicit-process automatic local current-head admission

The clean-room `proc_local_automatic_star_e.sv` shape now admits on the
ordinary route at public head `8eabd0440`. Canonical E and Xcelium 24.03-s004
agree on eight rows
`01110001`, `00110111`, `10111101`, `10110001`, `xxxxxxxx`, `zzzzzzzz`,
`00011001`, and `01001111`. Icarus Verilog 13.0 refuses the unchanged
explicit automatic-lifetime source at its frontend boundary. This extends
the activation-local automatic storage receipt to an implicit sensitivity
process under IEEE 1800-2023 §§6.21 and 9.2.2.2.

## Inout port and connection boundary

On 2026-12-06 at public head `3f9f0fdd1`, the clean-room
`inout_repro.sv` source was freshly extracted with pyslang 11.0.0 under
IEEE 1800-2023. The envelope retains the parser-native `PortSymbol:InOut`
node, and the ordinary route refuses before hierarchy execution with
`decl 'pad': bidirectional inout net requires IEEE 1800-2023 §6.6 driver
resolution (PortSymbol:InOut)`. This is a loud boundary because the ordinary
E route does not yet model bidirectional net resolution across the child
connection. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agree on the eight source rows
`z,1,x,x,0,1,x,1` for the driven pad and observed value. No ordinary E
load or match is claimed.

## Specify-block boundary

On 2026-12-06 at public head `c992f41d3`, the clean-room
`specify_repro.sv` fixture was remeasured through the ordinary batch route.
The parser-native `SpecifyBlockSymbol:SpecifyBlock` remains retained, while
ordinary E refuses the module before execution. IEEE 1800-2023 §30 carries
path-delay timing information, which this zero-delay canonical route does not
model. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agree on all eight functional source rows
`0,0,0,1,x,z,0,0`. No ordinary E load or simulator match is claimed.

## Primitive-instance output-terminal boundary

On 2026-12-06 at public head `a3de399b5`, the clean-room
`primitive_repro.sv` fixture was remeasured through the ordinary batch route.
The built-in `and` primitive reaches eight ordinary canonical-E rows under
IEEE 1800-2023 §28. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) rejects
the unchanged legal source because its primitive output terminal is declared
as `logic`, while Xcelium 24.03-s004 runs the eight rows and matches E:
`0,0,0,0,x,x,0,1`. This frontend disagreement is retained as a named source
refusal; no two-simulator match or REAL-BLOCKS transition is claimed.

## Nested type-alias declaration boundary

On 2026-12-06 at public head `bb290d425`, the clean-room
`type_alias_nested_repro.sv` fixture was freshly extracted with pyslang 11.0.0
under IEEE 1800-2023. The parser-native nested `typedef struct` is retained,
but ordinary E refuses at `TypeAliasType:TypeAlias` before execution. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) reports its frontend limitation
`Unpacked structs not supported`; Xcelium 24.03-s004 accepts the unchanged
source and produces `00,01,10,11,xx,xx,01,10`, with the z input resolving to x
inside the two-state display path. No ordinary E match or two-simulator match
is claimed.

## Typed aggregate declaration family current-head measurement

On 2026-12-06 at public head `1b87ca725`, five typed aggregate clean-room
fixtures were freshly extracted with pyslang 11.0.0 under IEEE 1800-2023 and
remeasured through the ordinary canonical-E route.

| fixture | ordinary E | Icarus Verilog 13.0 | Xcelium 24.03-s004 |
|---|---|---|---|
| `typed_variable_repro.sv` | eight rows | `0000,0001,0010,0011,xxxx,zzzz,1111,1010` | same rows, matching E |
| `typed_value_repro.sv` | eight rows | `0000,0001,0010,0011,xxxx,zzzz,1111,1010` | same rows, matching E |
| `typed_named_value_repro.sv` | named `MemberAccessExpression:aggregate: unknown index` refusal at start | expected unpacked-struct frontend refusal | `xxxx` on all eight rows |
| `member_nested_repro.sv` | named `MemberAccessExpression:aggregate: unknown index` refusal at start | expected unpacked-struct frontend refusal | `xxxx` on all eight rows |
| `typed_variable_unpacked_repro.sv` | named `9.2.2.2: aggregate always_comb target path is invalid` refusal at start | expected unpacked-struct frontend refusal | `0000,0001,0010,0011,xxxx,zzzz,1111,1010` |

The first two rows supersede older refusal-era receipts and close the packed
aggregate typed-variable/value shapes. The remaining three retain loud
aggregate-path boundaries. No two-simulator match is claimed for those
refused shapes.

## Unpacked scalar typed-variable boundary

On 2026-12-06 at public head `fb90bf231`, the clean-room
`typed_variable_unpacked_scalar_repro.sv` fixture was freshly extracted and
admitted by ordinary canonical E. Its source-shaped unpacked struct variable
is read through a packed member under IEEE 1800-2023 §§7.2 and 11.8. The
uninitialized member remains x, so canonical E and Xcelium 24.03-s004 agree
on eight rows, all `xxxx`. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`)
retains its expected `Unpacked structs not supported` frontend refusal. This
is an ordinary admission with a simulator-specific source limitation, so no
two-simulator match is claimed.

## Unpacked typed-variable always-comb boundary current-head measurement

At public head `a37efcd7d`, `typed_variable_unpacked_repro.sv` was rerun
through the ordinary batch route. Canonical E retains the source-shaped
unpacked aggregate update and refuses it as
`9.2.2.2: aggregate always_comb target path is invalid`, preserving the
always-comb target-path rule. Icarus Verilog 13.0 rejects the unchanged
unpacked-struct source at its frontend. Xcelium 24.03-s004 accepts it and
produces `1100,1011,1110,0010,xxxx,zzzz,0100,1100`. No ordinary aggregate
target semantics or two-simulator match is claimed.

## Unconditional generate-case boundary

On 2026-12-07 at public head `9e2d6e8db`, the clean-room
`unconditional_case2.sv` fixture was remeasured through the ordinary batch
route. The parser-native generate-for case arms remain retained, but ordinary
E refuses the first arm as `CaseGenerate:unsupported` under IEEE 1800-2023
§27.4. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 agree on all eight source rows
`11,11,00,11,xx,zz,11,00`. No ordinary E match is claimed.

## Internal net z-startup current-head admission

On 2026-12-07 at public head `01bebe14c`, the clean-room
`net_z_signal.sv` fixture was remeasured through the ordinary batch route.
The undriven four-state internal wire follows IEEE 1800-2023 §6.6 and remains
represented as z in canonical E. All eight rows are `zzzzzzzz`, matching
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004.
This current admission covers the plain internal-wire metadata shape and does
not generalize to multi-driver, strength, or partial-driver nets.

## Output-net z-startup current-head admission

On 2026-12-07 at public head `d78c6f286`, the clean-room
`wire_output_port.sv` fixture was remeasured through the ordinary batch route.
The undriven four-state output wire follows IEEE 1800-2023 §6.6 and remains z
in canonical E. All eight rows are `zzzzzzzz`, matching Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004. This covers the plain
output-net startup metadata shape and leaves multi-driver and strength cases
outside the receipt.

## Negative-edge process current-head admission

At public head `8f88e4db0`, the clean-room `negedge_e.sv` control was rerun
through the ordinary batch route. The parser-native `always_ff @(negedge clk)`
process is admitted by canonical E, which retains the negative-edge event under
IEEE 1800-2023 §§9.2.2.1 and 9.4.2. Eight source cycles were compared with
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004.
Both simulators matched canonical E on `0,0,0,0,x,x,1,1`. This current
admission supersedes the older scalar-route `AlwaysPosedge:edge` refusal for
the simple negative-edge process. It does not claim support for negative-edge
asynchronous reset guards or mixed edge controls.

## Automatic function in latch current-head admission

At public head `8c9d9dd94`, the clean-room `latch_function_e.sv` fixture was
remeasured through the ordinary batch route. Its source-shaped automatic
function call in `always_latch` is admitted under IEEE 1800-2023 §§9.2.2.3
and 13.4. Canonical E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004 agree on eight rows
`x,x,x,x,x,x,0,1`. This supersedes the older `CallExpression:user-function`
refusal for the input-only latch-function shape and leaves functions with
side-effecting formals outside the receipt.

## Constant-context and latch timing boundaries current-head measurement

At public head `be5f5c53f`, three remaining clean-room boundaries were
remeasured through the ordinary batch route. The parser-native parameter
assignment pattern in `assignment_pattern_param_e.sv` is admitted and its
eight canonical-E rows `0111,1001,1100,0110,xxxx,xxxx,0111,1100` match
Xcelium 24.03-s004. Icarus Verilog 13.0 rejects the unchanged assignment
pattern syntax at its frontend, so no two-simulator match is claimed. This
shape follows IEEE 1800-2023 §10.9 and keeps the parameter aggregate source
shaped.

`case_inside_e.sv` remains an ordinary refusal at
`ValueRangeExpression` under §12.5.5. Icarus Verilog 13.0 rejects the source
syntax, while Xcelium 24.03-s004 accepts it and produces source rows
`00,00,00,10,00,00,00,10`. No canonical-E value is selected for the refused
case-inside form. `latch_delay_e.sv` remains an ordinary
`TimingInFuncNotAllowed` refusal under §9.2.2.3. Both pinned simulators reject
the unchanged delay inside `always_latch`, so no source rows are claimed.

## Replicated assignment-pattern boundary current-head measurement

## Current-head nested aggregate assignment boundary — 2026-12-07

At public head `960907e23`, `typed_nested_repro.sv` was rerun through the
ordinary batch route. Canonical E returned zero cycles with the named
`MemberAccessExpression:aggregate: path in 'state' is invalid` refusal.
Icarus Verilog 13.0 refused the unchanged unpacked-struct source, and Xcelium
24.03-s004 refused the generated packed-array testbench connection as an
incompatible unpacked-struct port. No simulator value or two-simulator match
is claimed.

## Current-head named unpacked aggregate boundary — 2026-12-07

At public head `b9408cee9`, `typed_named_unpacked.sv` was rerun through the
ordinary batch route. Canonical E returned zero cycles with the named
`decl 'state': unrecoverable packed dimensions` refusal. Icarus Verilog 13.0
refused the unchanged unpacked-struct source, while Xcelium 24.03-s004
produced eight source-only `xxxx` rows. No ordinary match is claimed.

## Current-head aggregate port-connection boundary — 2026-12-07

At public head `bdb6542f1`, `port_connection_target_struct_array.sv` was
rerun through the ordinary batch route. The route returned zero cycles before
the batch marker, preserving the existing aggregate port-connection boundary.
Icarus Verilog 13.0 refused the unchanged unpacked-struct source, while
Xcelium 24.03-s004 produced source-only rows
`0000,0000,0000,1111,xxxx,zzzz,1111,1111`. No ordinary match is claimed.

## Current-head unpacked aggregate process boundary — 2026-12-07

At public head `3b62d57c5`, `typed_variable_unpacked_repro.sv` was rerun
through the ordinary batch route. Canonical E retained the named
`9.2.2.2: aggregate always_comb target path is invalid` refusal. Icarus
Verilog 13.0 refused the unchanged unpacked-struct source, while Xcelium
24.03-s004 produced source-only rows
`1100,1011,1110,0010,xxxx,zzzz,0100,1100`. No ordinary match is claimed.

## Current-head nested type-alias boundary — 2026-12-07

At public head `41f7ab30f`, `type_alias_nested_repro.sv` was rerun through
the ordinary batch route. Canonical E retained the named `TypeAliasType:TypeAlias`
refusal. Icarus Verilog 13.0 refused the unchanged unpacked-struct source,
while Xcelium 24.03-s004 produced source-only rows `11,10,01,01,xx,zz,00,10`.
No ordinary match is claimed.

## Current-head named aggregate-member boundary — 2026-12-07

At public head `d73b3f2d5`, `typed_named_value_repro.sv` was rerun through
the ordinary batch route. Canonical E retained
`MemberAccessExpression:aggregate: unknown index`. Icarus Verilog 13.0
refused the unchanged unpacked-struct source, while Xcelium 24.03-s004
produced eight source-only `xxxx` rows. No ordinary match is claimed.

## Current-head nested aggregate-member boundary — 2026-12-07

At public head `dd1752e22`, `member_nested_repro.sv` was rerun through the
ordinary batch route. Canonical E retained
`MemberAccessExpression:aggregate: unknown index`. Icarus Verilog 13.0
refused the unchanged unpacked-struct source, while Xcelium 24.03-s004
produced eight source-only `xxxx` rows. No ordinary match is claimed.

At public head `16ecb093d`, `assignment_pattern_replicated_e.sv` was rerun
through the ordinary batch route. Canonical E still executes eight rows for
the source-shaped packed assignment-pattern node, while both pinned
simulators reject the unchanged legal-looking source. Icarus Verilog 13.0
reports a syntax refusal and Xcelium 24.03-s004 reports `APRPST`, because
IEEE 1800-2023 §10.9 forbids replication in a structure assignment pattern.
The ordinary rows are retained as a loader receipt, with no simulator match
claimed and no semantics selected from either frontend refusal.

## Generated-memory topology current-head remeasurement

At public head `21d5d3d2f`, the two parameter points of
`generated_memory_chain.sv` were rerun through the ordinary batch route. At
W=4, canonical E now refuses `Resize:target-narrower-than-expression`. The
eight source rows diverge between Icarus Verilog 13.0, which reports
`zzz0,zzz1,zzz0,zzz0,zzzx,zzzz,zzz1,zzz1`, and Xcelium 24.03-s004, which
reports `xxx0,xxx1,xxx0,xxx0,xxxx,xxxz,xxx1,xxx1`.

At W=8, canonical E runs eight rows and matches Xcelium on all rows
`xxxxxxx1,xxxxxxx0,xxxxxxx1,xxxxxxx0,xxxxxxxx,xxxxxxxz,xxxxxxx0,xxxxxxx1`.
Icarus instead reports the corresponding rows with high-impedance upper bits,
`zzzzzzz1,zzzzzzz0,zzzzzzz1,zzzzzzz0,zzzzzzzx,zzzzzzzz,zzzzzzz0,zzzzzzz1`.
This remains a simulator disagreement and a parameter-dependent width wall.
No simulator value is selected and no generated-memory semantics are claimed.

The same generated-memory control was remeasured at public head `88fc3bfd4`
after the elaboration-time constant-width cast landing. The W=4 and W=8
results are unchanged. W=4 still refuses `Resize:target-narrower-than-expression`
and the two simulators diverge on source rows. W=8 still matches Xcelium and
diverges from Icarus through the high-impedance upper bits. The cast landing
does not widen this generated-memory shape.

## Nested unpacked-memory rank current-head boundary

At public head `e21da53bc`, the nested-memory rank controls
`nested_unpacked_target.sv` and `nested_memory_rank_param.sv` were rerun at
their default and parameter points. Canonical E refuses every point with the
named `UnpackedDecl:rank` boundary. Icarus Verilog 13.0 and Xcelium 24.03-s004
agree on all source rows, including x/z data, at the default target and at
W/L/A = 4/2/2 and 8/3/2. The current receipt confirms that the canonical
one-rank storage route has not widened to nested unpacked memory. No storage
semantics are inferred from the source matches.

## Nested-array assignment and package aggregate boundaries

At public head `b234ac7e1`, the storage-family controls were rerun through the
ordinary batch route. `nested_array_assign_20261119.sv` remains refused at
`UnpackedDecl:rank` for W/R/C = 8/2/2 and 8/3/2. Icarus Verilog 13.0 and
Xcelium 24.03-s004 agree on all sixteen source rows, including unknown startup
and x/z data.

`assignment_pattern_storage_refuse.sv` remains refused at
`ParamRef:package-aggregate` in canonical E. Icarus Verilog 13.0 rejects the
unpacked package aggregate syntax, while Xcelium 24.03-s004 accepts the source
and reports `0,1,0,0,x,x,0,1`. No simulator value is selected and no package
aggregate storage semantics are claimed.

## Automatic function-local array boundary current-head measurement

At public head `1a778377b`, `function_local_array.sv` was rerun through the
ordinary batch route. Canonical E retains the automatic function and refuses
its unpacked local-array assignment target as
`AssignmentExpression:function-local-target`. Icarus Verilog 13.0 and
Xcelium 24.03-s004 both accept the unchanged source and agree on all eight
rows `00110010,00010111,10011001,11011100,xxxxxxxx,xxxxxxxx,11001100,11010111`.
The source match records the function-local storage behavior without selecting
an ordinary-E meaning for the refused target.

## Static procedural-local initializer boundary current-head measurement

At public head `694b10bbb`, `proc_local_static_init_e.sv` was rerun through
the ordinary batch route. Canonical E admits the source-shaped static local
initializer in `always_ff` and matches Icarus Verilog 13.0 on eight rows
`xxxxxxxx,01011010,01011010,00011000,00011000,00011000,00011000,10010010`.
Xcelium 24.03-s004 rejects the unchanged source with its local-static
initializer warning followed by `MULAXX` multiple-driver diagnostics. This is
recorded as a simulator-specific frontend/elaboration refusal, with no
two-simulator match claimed and no alternate static-lifetime meaning chosen.

## Package constant-function child boundary current-head measurement

At public head `9d52413f8`, `constant_function_top.sv` was rerun at N=1 and
N=4. Canonical E retains the package function and refuses the localparam
constant context as `localparam 'W': function 'vbits' in a constant context`.
Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on all sixteen source rows,
including x/z inputs, at both parameter points. The source agreement records
the exact §§6.20.2 and 13.4 boundary without selecting a constant-function
semantics that the ordinary route does not model.

## Untyped localparam width boundary current-head measurement

At public head `56006090c`, `untyped_localparam_exact.sv` was rerun at N=8
and N=10000. Canonical E retains the source-shaped localparam and refuses its
width metadata as `Constant:untyped-width`. Icarus Verilog 13.0 and Xcelium
24.03-s004 agree on all sixteen source rows, including x/z inputs, at both
parameter points. The receipt preserves the IEEE 1800-2023 §6.20.2 width
boundary without choosing a simulator-specific untyped-constant rule.

## Unpacked aggregate-member boundary current-head measurement

At public head `cda5957b6`, `typed_named_value_repro.sv` and
`member_nested_repro.sv` were rerun through the ordinary batch route. Canonical
E refuses both parser-shaped aggregate member paths as
`MemberAccessExpression:aggregate: unknown index`. Icarus Verilog 13.0
rejects both unchanged sources with its expected `Unpacked structs not
supported` frontend diagnostic. Xcelium 24.03-s004 accepts both sources and
produces eight `xxxx` rows for each. No ordinary aggregate-member semantics or
two-simulator match is claimed.

## Parameterized assignment-pattern current-head boundary

At public head `946e8e8e0`, `assignment_pattern_param_width_e.sv` was
remeasured at W=2 and W=4 through the ordinary batch route. Canonical E
executes eight rows at each point. Xcelium 24.03-s004 matches all rows,
`11,10,00,00,xx,xx,01,11` at W=2 and
`1111,0110,1011,1101,xxxx,xxxx,0001,1001` at W=4.
Icarus Verilog 13.0 rejects the faithful parameterized assignment-pattern
syntax at its frontend, so no paired Icarus value is claimed. This is a
source-frontend boundary, not a canonical-E refusal.

## Nested unpacked-array element current-head receipt

At public head `abe1fc74a`, the clean-room `nested_array_element.sv`
fixture was freshly extracted under IEEE 1800-2023 and passed through the
ordinary refusal census with no refusal. Its fixed-rank unpacked-array element
reads are admitted on the ordinary route. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree on the source rows
`01`, `10`, and `zx`, including unknown and high-impedance array elements.
No new refusal or REAL-BLOCKS transition is claimed.

## Package-dependent width current-head receipt

At public head `f0028d42a`, the clean-room
`package_param_dependent_width_e.sv` fixture was freshly extracted under
IEEE 1800-2023 and admitted by the ordinary route. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree on all eight rows,
including x/z input values: `11010000,01010000,00111001,11111011,xxxxxxxx,xxxxxxxx,01011110,00000100`.
The package parameter-dependent packed width remains source-shaped through
loading, with no refusal or REAL-BLOCKS transition.

## Companion-file inventory closure

The remaining `.sv` names in the shared clean-room directory after the wall
measurements are support files, not additional wall fixtures. The `*_tb.sv`
files are source testbenches for already-recorded modules, and
`package_localparam_child_e.sv` is a malformed duplicate carrying literal
backslash-newline text rather than a parser-ready source fixture. They are
excluded from the 51-source wall inventory and do not represent unmeasured
construct families.

## Generated-memory post-revert correction

At current public head `906265be7`, after the public revert of the
elaboration-time constant-width cast admission, the generated-memory control
was rerun. W=4 still refuses `Resize:target-narrower-than-expression`. W=8
still runs, but Icarus Verilog 13.0 diverges through high-impedance upper bits
while Xcelium 24.03-s004 matches canonical E on all eight rows. The earlier
`88fc3bfd4` cast-landing paragraph is historical and is superseded by this
post-revert measurement. No generated-memory semantics or REAL-BLOCKS
transition is claimed.


## Current-head case-inside boundary — 2026-12-06T16:01Z

At public head `f676ed782`, the clean-room `case_inside_e.sv` fixture remains a
faithful IEEE 1800-2023 §12.5.5 case-inside source. The ordinary canonical-E
route refuses it by name as `ValueRangeExpression` before execution. The
source-shaped batch command
`TMPDIR=<lane-local>/tmp PATH=<pinned-Icarus> python3
harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180
--lean-group-size 1 --only case_inside_e` reports eight Xcelium 24.03-s004
source rows `00,00,00,10,00,00,00,10`. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) rejects the unchanged case-inside syntax at its
frontend. No ordinary load or two-simulator match is claimed.


## Current-head latch-delay boundary — 2026-12-06T16:11Z

At public head `cb1eb1142`, `latch_delay_e.sv` remains a named ordinary-route
refusal, `TimingInFuncNotAllowed`, for its blocking delay inside
`always_latch` under IEEE 1800-2023 §9.2.2.3. The current batch command
`TMPDIR=<lane-local>/tmp PATH=<pinned-Icarus> python3
harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180
--lean-group-size 1 --only latch_delay_e` reports source rejection from both
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004.
No ordinary load or simulator value is claimed.


## Current-head replicated assignment-pattern boundary — 2026-12-06T16:27Z

At public head `1e1a60ef5`, `assignment_pattern_replicated_e.sv` remains admitted
by canonical E for eight source-shaped rows, while both pinned simulators
reject the unchanged source. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) reports a syntax error on the replicated
assignment pattern. Xcelium 24.03-s004 reports `APRPST`, the IEEE
1800-2023 §10.9 restriction that a structure assignment pattern cannot use
replication. No simulator value is selected for this legal-source boundary.


## Current-head package constant-function boundary — 2026-12-06T16:56Z

At public head `9560f0838`, `constant_function_top.sv` remains refused by
canonical E at both parameter points, N=1 and N=4, with
`localparam 'W': function 'vbits' in a constant context`. Icarus Verilog
13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree on all
sixteen source rows, including x/z inputs. The boundary is covered by IEEE
1800-2023 §§6.20 and 13.4. No ordinary load or E value is claimed.


## Current-head untyped-localparam boundary — 2026-12-06T17:07Z

At public head `6e04df0e5`, `untyped_localparam_exact.sv` remains a named
canonical-E refusal, `Constant:untyped-width`, at N=8 and N=10000. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 agree on
all sixteen source rows, including x/z inputs. This retains the IEEE
1800-2023 §5.7.1 boundary and claims no ordinary load or E value.


## Current-head package aggregate-pattern boundary — 2026-12-06T17:17Z

At public head `80300b9ce`, `assignment_pattern_storage_refuse.sv` remains a
canonical-E refusal, `unsupported expression 'ParamRef:package-aggregate'`,
for the package aggregate default. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) syntax-refuses the unchanged source. Xcelium
24.03-s004 produces eight source rows `0,1,0,0,x,x,0,1`. No ordinary load
or two-simulator match is claimed.

## Current-head hierarchical package constant-function admission — 2026-12-06

The clean-room constant_function_child.sv fixture now passes the ordinary
hierarchy route at N=1 and N=4. Canonical E runs eight rows at each point.
Icarus Verilog 13.0 (s20250103-64-gdad78d525) and Xcelium 24.03-s004
match all sixteen rows, including x/z inputs. The fix evaluates each
module's parser-native function table in its declaring scope and substitutes
the parent at the concrete point before merging child ports.

## Real-code loader wall proposal classification — 2026-12-06

The two reproducers in the clean-room proposal folder supplied with the audit
packet are existing families, not new families. parameter_width/fifo_width.sv
is the parameter-dependent explicit-cast and constant-width family. Its
approved extractor succeeds, while load_design_sv2 refuses the default
differential with localparam LAST: unsupported node
ConversionExpression:parameter-dependent-width in a constant context.
invalid_constant/const_invalid.sv is the unresolved package-qualified
constant/default differential family. Extraction with --allow-diagnostics
retains one frontend diagnostic, and load_design_sv2 refuses with localparam W:
unsupported node InvalidExpression in a constant context. Both are legal-source
loader walls to cover with the existing parameter and constant-evaluation
family rows. No new semantic family is opened from these reproducers.

## Real-code proposal source evidence — 2026-12-06

Icarus Verilog 13.0 and Xcelium 24.03-s004 both reject fifo_width.sv at
DEPTH=1 because the parameter-dependent cast width is zero. Both accept
DEPTH=4 and produce dout=01011010 for the source test row. Both simulators
reject const_invalid.sv because the referenced package cannot be bound. Icarus
reports an invalid module item and Xcelium reports NOPBIND. These source
boundaries remain separate from the ordinary loader diagnostics.

## Current-head wall remeasurement — 2026-12-09

At the current public head, the bounded command
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only always_latch_e primitive_repro specify_repro struct_port_assign_e ibex_lockstep_offset_e typed_nested_repro`
used Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004. `always_latch_e` returned eight ordinary rows and matched both
simulators on every row. `primitive_repro` returned eight ordinary rows and
Xcelium matched all rows, while Icarus refused the unchanged output-logic
primitive terminal at its frontend. `specify_repro` retained the named
`SpecifyBlockSymbol:SpecifyBlock` ordinary refusal under IEEE 1800-2023 §30
and both simulators matched all eight functional source rows. The
`typed_nested_repro` ordinary route retained
`MemberAccessExpression:aggregate: path in 'state' is invalid`; Icarus and
Xcelium both refused the unchanged unpacked-struct testbench source. The
struct-port and package-function probes in the same bounded batch remained
unchanged. No real-design admission transition is claimed.

## Current-head multi-output latch receipt — 2026-12-09

At public head `e8962a853`, the clean-room `latch_multi_e.sv` fixture was
rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only latch_multi_e`.
The ordinary route produced eight rows. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched every row,
including the initial unknown values and the later multi-output captures
`1010/1011` and `0000/1110`. No new semantic admission or REAL-BLOCKS
transition is claimed.

## Current-head internal net z receipt — 2026-12-09

At public head `2148810c8`, the clean-room `net_z_signal.sv` fixture was
rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only net_z_signal`.
The ordinary route produced eight rows. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched every row,
with the undriven eight-bit net remaining `zzzzzzzz` throughout. This
remeasures the plain §6.6 startup-metadata shape and claims no new
multi-driver or strength semantics.

## Current-head output-net z receipt — 2026-12-09

At public head `54204e9f8`, the clean-room `wire_output_port.sv` fixture was
rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only wire_output_port`.
The ordinary route produced eight rows. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched every row,
with the undriven eight-bit output net remaining `zzzzzzzz` throughout.
This remeasures the plain §6.6 output-net startup shape and claims no new
multi-driver or strength semantics.

## Current-head generate-local parameter receipt — 2026-12-09

At public head `d0efa2a16`, the clean-room generate-local parameter fixtures
were rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only generate_parameter generate_typed_localparam generate_typed_localparam_param`.
The ordinary route produced eight rows at each W=8 and W=3 point for all
three fixtures. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 matched every ordinary row, including x inputs. The measured
family covers untyped and typed generate-local parameter declarations and the
parameterized typed counterpart under IEEE 1800-2023 §27.4.

## Current-head generate-local hierarchy receipt — 2026-12-09

At public head `7dd583c3d`, the clean-room `generate_local_hierarchy.sv`
fixture was rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only generate_local_top`.
The ordinary route produced eight rows at N=1 and N=4. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched all 16 rows,
including x and z inputs. This covers the parameterized child and
unconditional generate-local hierarchy path under IEEE 1800-2023 §§23.2.2
and 27.4.

## Current-head constant-width arithmetic receipt — 2026-12-09

At public head `c5e298cf6`, the constant-width arithmetic family was rerun
with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only constant_width_conversion localparam_shift parameterized_size_cast_canonical_e parameterized_constant_cast_e`.
The ordinary route produced eight rows for each parameter point. The
parameterized-size cast ran at W=2 and W=12, the constant cast at N=1 and
N=4, and the two localparam arithmetic fixtures at E=8 and E=4. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched all
64 ordinary rows per simulator, including x/z rows where the source exposes
those values. This covers the admitted §11.2/§11.4 constant-expression and
width-conversion paths without claiming a new unsupported constant context.

## Current-head packed-enum dimension receipt — 2026-12-09

At public head `269a6fb77`, the clean-room packed-enum fixtures were rerun
with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only packed_enum_dimension packed_enum_dimension_repro`.
The ordinary `packed_enum_dimension.sv` route produced eight rows and matched
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 on all
rows, including x inputs. The repro fixture remained a named ordinary refusal
`EnumValueSymbol:unsized-literal-member` at W=2 and W=4; both simulators
matched all 16 source rows, including x inputs. No packed-enum dimension
semantics were admitted by the refusal fixture.

## Current-head typed net receipt — 2026-12-09

At public head `6e4ece4e6`, the clean-room `typed_unpacked_net.sv` fixture
was rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only typed_unpacked_net`.
The ordinary route produced eight rows. Icarus Verilog 13.0
(`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 matched every row,
including x and z values. This current receipt covers the parser-shaped typed
net declaration under IEEE 1800-2023 §6.8 and claims no unrelated aggregate
or multi-driver net semantics.

## Current-head inout-port refusal receipt — 2026-12-09

At public head `d242f6719`, the clean-room `inout_port_fixture.sv` row was
rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_ports_inout_port --sim both --backend run2 --workdir <lane-local>/tmp/inout --no-xcheck --verbose`.
The ordinary route retained the named `PortSymbol:InOut` refusal. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 were printed
by the command, and no executor value or simulator match is claimed for this
refusal-only row.

## Current-head explicit port-expression refusal receipt — 2026-12-09

At source commit `c6c47bcea`, the registered clean-room
`loader_ports_explicit_port` fixture was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_ports_explicit_port --sim both --backend run2 --workdir <lane-local>/tmp/explicit-port --no-xcheck --verbose`.
The ordinary route retained the named `PortSymbol:explicit-expression`
refusal. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 were printed by the command, and no executor value or simulator
match is claimed for this refusal-only row.

## Current-head signed-width port refusal receipt — 2026-12-09

At public head `9f9391aff`, the registered clean-room
`loader_ports_signed_width` fixture was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_ports_signed_width --sim both --backend run2 --workdir <lane-local>/tmp/signed-width --no-xcheck --verbose`.
The ordinary route retained the named `PortConn:signed-width` refusal. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 were printed
by the command, and no executor value or simulator match is claimed for this
refusal-only row.

## Current-head net-width port refusal receipt — 2026-12-09

At public head `7050746cd`, the registered clean-room
`loader_ports_net_width` fixture was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_ports_net_width --sim both --backend run2 --workdir <lane-local>/tmp/net-width --no-xcheck --verbose`.
The ordinary route retained the named `PortConn:net-width` refusal. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 were printed
by the command, and no executor value or simulator match is claimed for this
refusal-only row.

## Current-head unsized x/z port refusal receipt — 2026-12-09

At checked-out source `ec9ff2847` (public master advanced afterward), the
registered clean-room `loader_ports_unsized_xz` fixture was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_ports_unsized_xz --sim both --backend run2 --workdir <lane-local>/tmp/unsized-xz --no-xcheck --verbose`.
The ordinary route retained the named `PortConnection:unsized-xz` refusal.
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 were
printed by the command, and no executor value or simulator match is claimed
for this refusal-only row.

## Current-head instance-array refusal receipt — 2026-12-09

At checked-out source `b45c49556` (public master advanced afterward), the
registered clean-room `loader_hierarchy_instance_array` row was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_hierarchy_instance_array --sim both --backend run2 --workdir <lane-local>/tmp/instance-array --no-xcheck --verbose`.
The ordinary route retained the named `InstanceArraySymbol:InstanceArray`
refusal. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 were printed by the command, and no executor value or simulator
match is claimed for this refusal-only row.

## Current-head minimal instance-array refusal receipt — 2026-12-09

At checked-out source `bc17540fa` (public master advanced afterward), the
registered clean-room `loader_hierarchy_instance_array_minimal` row was
checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_hierarchy_instance_array_minimal --sim both --backend run2 --workdir <lane-local>/tmp/instance-array-min --no-xcheck --verbose`.
The ordinary route retained the named `InstanceArraySymbol:InstanceArray`
refusal. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 were printed by the command, and no executor value or simulator
match is claimed for this refusal-only row.

## Current-head interface-port refusal receipt — 2026-12-09

At public head `8d5502e00`, the registered clean-room
`loader_hierarchy_interface_port` row was checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_hierarchy_interface_port --sim both --backend run2 --workdir <lane-local>/tmp/interface-port --no-xcheck --verbose`.
The ordinary route retained the named `InterfacePortSymbol:InterfacePort`
refusal. Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium
24.03-s004 were printed by the command, and no executor value or simulator
match is claimed for this refusal-only row.

## Current-head aggregate output-port refusal receipt — 2026-12-09

At checked-out source `2653d21e5` (public master advanced afterward), the
registered clean-room `loader_hierarchy_aggregate_output_port` row was
checked with
`TMPDIR=<lane-local>/tmp python3 harness/sv/diff_test2.py --case loader_hierarchy_aggregate_output_port --sim both --backend run2 --workdir <lane-local>/tmp/aggregate-output --no-xcheck --verbose`.
The ordinary route retained the named `PortSymbol:type` refusal. Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004 were printed
by the command, and no executor value or simulator match is claimed for this
refusal-only row.

## Current-head packed-enum parameter/case refusal receipt — 2026-12-09

At checked-out source `937a7b3bb` (public master advanced afterward), the
parameterized packed-enum fixtures were rerun with
`TMPDIR=<lane-local>/tmp python3 harness/sv/batch_receipt.py --cleanroom-dir <cleanroom> --ordinary-timeout 180 --lean-group-size 1 --only packed_enum_param_e packed_enum_case_e`.
Both fixtures at W=2 and W=4 retained the ordinary named refusal
`unsupported expression 'ConversionExpression:parameter-dependent-width'`.
Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) and Xcelium 24.03-s004
matched all 32 source rows, including x inputs. No ordinary enum value or
parameter-dependent packed-width semantics is claimed.

## Nested package packed-member `$bits` admission — 2026-12-14

The neutral fixture `nested_package_bits_e` now loads on the ordinary route.
The approved extractor retains the package-qualified packed-struct member as a
typed `$bits` query, and canonical E evaluates the declared signal at width 8.
Its canonical row is `q=10100101`; Icarus Verilog 13.0 and Xcelium 24.03-s004
accept the source and agree with that row. The fixture is kept in the tree so
the admission is reproducible rather than documented-only.

## Parameter-dependent sized constant admission — 2026-12-14

The neutral fixture `parameter_dependent_sized_constant_e` now loads on the
ordinary route. Constant-context sized casts retain their source-shaped width
expression and the constant evaluator resolves that width at each parameter
point (§§6.24.1, 11.8.2). Canonical E, Icarus Verilog 13.0, and Xcelium
24.03-s004 agree on the `D=1`, `D=2`, and `D=4` row `q1=0 q2=10 q4=1010`.
The fixture and envelope are committed so this admission is reproducible.

## Constant-function select admission — 2026-12-14

The neutral fixture `constant_function_selects_e` now loads on the ordinary
route. In the constant-function context, the approved extractor retains the
dynamic indexed part-select's source-shaped bounds, and `Param.lean` binds a
one-dimensional packed package vector as a source-shaped element table before
evaluating `cap` (§§6.24, 11.5.1, 13.4.3). Canonical E, Icarus Verilog 13.0,
and Xcelium 24.03-s004 agree on the default-parameter row `y=0111`.

## Default-clock SVA AST admission — 2026-12-14

The neutral fixture `sva_property_ast_default_clock_e` now retains the
parser-native default clocking event as the property clock. The approved
extractor resolves the enclosing `ClockingBlockSymbol` and emits the same
structured `SvaCheck` shape as an explicit `@(posedge clk)` property; canonical
`SvaContract.ofProperty` accepts `p_default` with `clock="clk"`. No simulator
oracle result is claimed for assertion execution in this metadata-only fixture.

## Scoped package-member `$bits` admission — 2026-12-14

The neutral fixture `scoped_member_bits_e` records the separate-package form
`$bits(header_zero.sequence_f)`. The approved extractor keeps Slang's resolved
member width as parser metadata; canonical E elaborates `W=8` and runs the
source-shaped continuous assignment. Icarus Verilog 13.0 and Xcelium
24.03-s004 agree with E on `b=00000000,10100101,xxxxxxxx,zzzzzzzz`.

## Time-zero ordering receipt — 2026-12-14

The neutral fixture `time_zero_ordering_e` is now reproducible on the ordinary
route. It retains `AlwaysComb` plus `AlwaysPosedge` and exposes the explicit
`Schedule:cross-step` and `Schedule:edge-level` obligations for `comb_value`;
canonical E, Icarus Verilog 13.0, and Xcelium 24.03-s004 each pass their
four-row schedule harness. The canonical and simulator harnesses intentionally
sample different initial points, as recorded by the independent audit.
