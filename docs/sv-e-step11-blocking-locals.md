# E Step 11: blocking locals in `always_ff`

This clean-room fixture is
[`blocking_local_always_ff_step11.sv`](../Examples/system-verilog/sem2/blocking_local_always_ff_step11/blocking_local_always_ff_step11.sv).
One `always_ff @(posedge clk)` declares a four-state block-local `logic [3:0]
t`, assigns it with blocking statements, and samples it into two nonblocking
architectural outputs.  The envelope and source shape are checked by
`agree.lean`. The frontend also retains Slang's scope and resolved lifetime
metadata. This is frontend preservation and source-oracle evidence;
blocking-local execution in E is still incomplete.

IEEE 1800-2023 §9.2.2.4 gives the `always_ff` event and single-writer
restrictions.  The local declaration and its blocking assignments are still in
the process's active-region execution.  The default block-variable lifetime
rules in §6.21 make `t` a private static variable of this named procedural
block; it is not a module signal and no other process may write it.  The
nonblocking assignments to `q` and `q_not` sample the local values in the
active region and commit them in the NBA region.

The proposed E rule is a scoped edge frame: on each edge, enter the named
block's local store, execute blocking assignments left to right against the
pre-edge module view and the local store, evaluate RHS expressions for NBA
updates immediately, then commit the queued module writes.  The frame retains
the local's static value between activations, while the fixture's first
assignment makes the observed result independent of its initial unknown value.
Automatic blocks, local declarations with initializers, local arrays, loops,
and local variables used as NBA targets remain separate loud boundaries until
their own storage rules are specified.  A blocking assignment to a module
variable remains refused under the `always_ff` profile even when this local
shape is admitted.

## Differential rows

The testbench is [`blocking_local_always_ff_step11_tb.sv`](../Examples/system-verilog/sem2/blocking_local_always_ff_step11/blocking_local_always_ff_step11_tb.sv).
Icarus Verilog 13.0 and Xcelium 24.03-s004 agree:

| row | `d` | `q` | `q_not` |
| --- | --- | --- | --- |
| `first` (before the first edge) | `xxxx` | `xxxx` | `xxxx` |
| `local_0000` | `0000` | `0000` | `1111` |
| `local_1010` | `1010` | `1010` | `0101` |
| `local_xz01` | `xz01` | `xz01` | `xx10` |
| `local_zzzz` | `zzzz` | `zzzz` | `xxxx` |

Static block locals retain the existing scoped-storage boundary. Automatic
locals on the ordinary edge and implicit-process routes now use an
activation-local four-state store. At public head `1394d6374`, the current
clean-room
`proc_local_automatic.sv` receipt admits eight ordinary E cycles and matches
Xcelium 24.03-s004. Icarus Verilog 13.0 reports its explicit automatic-lifetime
frontend limitation, so no Icarus E/source match is claimed for that fixture.
The companion `proc_local_automatic_reentry.sv` shape also admits eight
ordinary rows at this head and matches Xcelium on eight `xxxxxxxx` rows, with
the same Icarus frontend refusal.
The initializer variant `proc_local_automatic_init.sv` likewise admits eight
ordinary rows and matches Xcelium on
`xxxxxxxx,00011000,00011000,01110111,01110111,01110111,01110111,00010111`,
with Icarus retaining the same frontend refusal.
The combinational variant `proc_local_automatic_comb.sv` admits eight rows
and matches Xcelium on
`01101010,01111011,10100100,00011001,xxxxxxxx,zzzzzzzz,00100000,10010000`,
with the same Icarus frontend refusal.
The E edge executor's next explicit boundary remains
`9.2.2.4: blocking assignment in always_ff is outside E-core-1` for the
source shapes that reach it.

The acceptance command was the clean-room batch receipt for
`proc_local_automatic` with `--ordinary-timeout 180` and `--lean-group-size 1`.
Canonical E and Xcelium produced
`xxxxxxxx`, `10001110`, `10001110`, `00101011`, `00101011`,
`00101011`, `00101011`, `00011110`. Icarus refused the unchanged source at
its automatic-lifetime frontend boundary.

## Static storage and scope evidence

[`static_local_lifetime_step11.sv`](../Examples/system-verilog/sem2/blocking_local_always_ff_step11/static_local_lifetime_step11.sv)
adds a parameterized `W`-bit implicit-static local, a two-state local, an
explicit-static signed local, and a nested block with another local named
`t`. Its testbench distinguishes old and new NBA samples around blocking
writes, re-entry without an assignment, partial reset, two-state x/z
conversion, and signed widening. Static locals retain their value even when
their block performs no write (§6.21). Four-state locals start at x and
two-state locals at zero (§6.8, Table 6-7); the outputs start at x.

The extractor retains the declaration inside its original Block. A
storage-bearing Block carries its Slang name, lexical/hierarchical paths and
default lifetime. A LocalDecl carries Slang's resolved lifetime, paths,
signed/two-state metadata, symbolic declared type and its existing optional
initializer. The resolved width is evidence for the default parameter point,
not a substitute for the declaration's dimension AST. Slang's printed paths
omit anonymous scopes and are not unique identities: the source spans and
enclosing tree must also be preserved. Other blocks keep their existing
envelope fields. No local is lifted to module storage by this change.

The source rows below use `W=4`. Columns are `q_old`, `q_new`, `q_shadow`,
`q_known`, `q_signed`. Icarus 13.0 and readiness-gated Xcelium 24.03-s004
verify both tables. The repeated rows intentionally test static retention.

| action | `q_old` | `q_new` | `q_shadow` | `q_known` | `q_signed` |
| --- | --- | --- | --- | --- | --- |
| before first edge | `xxxx` | `xxxx` | `xxxx` | `xxxx` | `xxxxxxxx` |
| no write | `xxxx` | `xxxx` | `xxxx` | `0000` | `xxxxxxxx` |
| load `1010` | `xxxx` | `1010` | `0101` | `0000` | `11111010` |
| no write | `1010` | `1010` | `0101` | `1010` | `11111010` |
| load `xz01` | `1010` | `xz01` | `xx10` | `1010` | `xxxxxz01` |
| no write | `xz01` | `xz01` | `xx10` | `0001` | `xxxxxz01` |
| load `zzzz` | `xz01` | `zzzz` | `xxxx` | `0001` | `zzzzzzzz` |
| no write | `zzzz` | `zzzz` | `xxxx` | `0000` | `zzzzzzzz` |
| partial reset | `0000` | `0000` | `xxxx` | `0000` | `00000000` |
| no write | `0000` | `0000` | `xxxx` | `0000` | `00000000` |

Run the source checks with
`python3 Examples/system-verilog/sem2/blocking_local_always_ff_step11/check.py`.
The checker prints simulator versions, readiness-gates Xcelium and verifies
all fifteen source rows. It explicitly claims no E execution result.

## Remaining E representation boundary

`Stmt2` currently has neither a scoped declaration nor a scoped Block node;
`Ingest2` therefore keeps LocalDecl loud. The E edge executor returns only
NBA issues, and its Active-phase frame proof leaves the complete store
unchanged. A persistent private-cell write cannot satisfy that frame.

The shared-representation review keeps `Stmt2` frozen: new constructs stay
in the envelope/PStmt frontend until the planned single `Sv.Ast` exists.
This packet preserves the metadata in the envelope; the existing PStmt
parser continues to mark the remaining unsupported combinations. The source
AST carries lifetime, type, and initializer metadata, and the admitted
automatic edge route now threads an activation-local result alongside the NBA
issues. E already provides typed stores and block segments in `VarId.path`,
which identify private cells without module-level hoisting. The one body
engine retains the fixed module sampling view while threading private writes
left to right. Automatic local initialization and lifetime are covered for
the admitted edge and implicit-process shapes. Automatic local arrays, local
NBA targets, and remaining static/local-initializer combinations remain loud
until their rules are specified.

## Current E review

On 2026-12-06, public master `60649f431` was checked after the automatic-local
route landed. The retained envelope preserves the named block, Slang scope
paths, resolved lifetime, signed/two-state metadata, symbolic type, and
optional initializer. The clean-room `proc_local_automatic.sv` receipt admits
the edge process and returns eight ordinary E rows matching Xcelium
24.03-s004. Icarus Verilog 13.0 still refuses the unchanged source at its
explicit automatic-lifetime frontend boundary. Static locals and the other
unsupported combinations retain their named boundaries.

This review uses the existing source-shaped PStmt and one E body engine.
Automatic private-cell state and NBA issues are threaded in one activation
result. Automatic local arrays, local initializers outside the admitted edge
shapes, loops, and local NBA targets remain named boundaries. Resolution,
`DecisionKnown`, `Spec2`, run2, and MemCycle are unchanged.
