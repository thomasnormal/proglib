# `$bits` package-constant member family design

**BITS-TIER DESIGN READY**

This document is the design gate for the loader wall reported on 2026-12-09.
It is a design-only slice. No extractor, envelope, or Lean implementation is
included. The design is based on public master `7cf7d1cc1ee6af6b1a3aecaaddc1b66a75d10ba4`.

## Boundary and standard meaning

IEEE 1800-2023 §20.6.2 defines `$bits(expression)` from the expression's
self-determined type. The query does not evaluate the expression. A packed
struct member has the member type specified by §7.2.1. A package localparam is
a constant expression bound under §6.20.2. Therefore a query such as
`$bits(p::z.a)` is a width query over the parser's resolved member type even
when `z` contains x or z bits.

The current neutral reproducer is

```systemverilog
package p;
  typedef struct packed { logic [3:0] a; } t;
  localparam t z = '0;
  localparam int W = $bits(z.a);
endpackage
module m(input logic [p::W-1:0] a, output logic [p::W-1:0] b);
  assign b = a;
endmodule
```

Slang, Icarus Verilog, and Xcelium accept the source. The current symbolic
extractor retains the source tree, while `load_design_sv2` stops with
`$bits argument outside the declared-signal tier`. The package width and the
dependent ports then become unbound. This is a loader-tier boundary, not a
parser disagreement.

### Current ordinary-route observation

On 2026-12-19 the approved extractor accepted the neutral
`scoped-member-bits.sv` source and retained `header_zero.sequence_f` as a
width-8 `PartSel` over the qualified package parameter. Loading that envelope
through `load_design_sv2` refused before constructing the design with these
first causes, in order:

```text
decl 'a': package-scoped parameter 'p_consts::W'
package parameter 'p_consts::header_zero' is not bound: aggregate default shape is unsupported
package parameter 'p_consts::W' is not bound: it reads 'p_consts::header_zero', which is not bound
```

The generic `$bits argument outside the declared-signal tier` text describes
the fallback reached by unsupported query forms. This packed-struct package
member reaches the earlier aggregate-default boundary, so the implementation
must remove or refine that boundary before the retained `PartSel` `$bits`
branch can be exercised. The source remains unchanged and no value is inferred
from its all-zero initializer.

## Existing width definitions and the reuse decision

The declared-signal extractor path already has the required member type-width
calculation. `_packed_struct_member` obtains Slang's resolved `member.type`,
calls `type_width_2s(member.type)`, and uses Slang's `member.bitOffset` for the
window. `type_width_2s` handles scalar, enum, packed-array, packed-struct, and
packed-union types while preserving the four-state and two-state distinction.
This is the definition to reuse for a package-constant member query. The
package route must ask Slang for the resolved type of the member expression and
pass that type through the same helper. It must not calculate a second width
from source ranges or from the package value bits.

The Lean declaration path has the corresponding declaration-width definition.
`coreMemTypeWidth` closes type calls and delegates to `PType.width` or
`PType.widthExact`; `PType.width` delegates packed dimensions to `PDim.width`.
That path computes the width of a retained `PType`, not the width of an
expression path. The eventual loader change must reuse these definitions when
the envelope carries the member's resolved packed type. It must not add a
parallel package-width arithmetic function.

Package constants are currently outside the declared-signal tier for a precise
reason. They have no signal declaration or flat storage cell. The envelope
retains ordinary package values in `IEnv.packageFVal` and aggregate metadata in
`PAggType` and `PackageAggValue`. `ctype` knows the width of a package parameter
and the width of `packageAggElem`, while `aggregateMember` is intentionally a
source-shaped signal path. Neither representation describes a struct-member
path rooted at a package constant. `evalInt` therefore reaches its existing
fallback error for this `$bits` argument. The value payload must remain
irrelevant to the width query, including x and z payloads.

The current extractor already retains this source through its existing
`PartSel` representation over a qualified `ParamRef`. In the neutral
reproducer, `_packed_struct_member` obtains the Slang member type and emits a
four-bit `PartSel` with the parser's member window. The loader change must use
that existing representation. It must not add a package-specific AST node,
flatten the value into a synthetic signal, or introduce a second member-width
calculator. `aggregateMember` remains the source-shaped path for a declared
aggregate signal, and `packageAggElem` remains the source-shaped path for a
package array element. The package-constant member case is the existing
`PartSel`/`ParamRef` case with a missing `$bits` query branch.

On the Lean side, `ctype` already computes the self-determined width of a
`PartSel` from its base and constant bounds, while `PDim.width` and
`PType.width` provide the retained declaration-type calculation. The repair
should route `$bits` of a retained `PartSel` through those definitions and
then through `coreMemTypeWidth` where a declaration type must be checked. It
must never inspect the package value payload to answer `$bits`.

## Declaration-order and refusal rules

Package constants are bound in declaration order under §6.20.2. A query may
refer only to an earlier bound package constant or to a type already visible
at the query. A missing package, missing member, tagged or unpacked aggregate,
dynamic member index, unsupported member type, or a width that cannot be
represented by the retained `PType` remains a loud refusal naming the parser
node and the reason. A package value containing x or z does not by itself cause
`$bits` to refuse because §20.6.2 does not evaluate the value.

The extractor continues to use Slang as the sole parser. It reads Slang's
resolved expression type and member path node-for-node. No source text is
reparsed, no member is lowered into a synthetic signal, and no generate loop is
unrolled. The envelope remains conservative at parameter points. A member
layout that changes with a module parameter is retained only when the existing
per-point type metadata proves the width at every probed point. Otherwise the
query is refused as a default-point layout.

## Differential row matrix

The implementation package must add neutral fixtures and rows for all four
expression families below. Each family is exercised in all three consuming
contexts, giving twelve context rows before parameter and four-state variants.

| expression family | required source shape | width consumer 1 | width consumer 2 | width consumer 3 |
| --- | --- | --- | --- | --- |
| direct member | `localparam int W = $bits(pkg::z.a)` | port range `[W-1:0]` | explicit cast `W'(x)` | generate bound `for (genvar i=0; i<W; ++i)` |
| nested member | `pkg::z.outer.inner` | port range `[W-1:0]` | explicit cast `W'(x)` | generate bound |
| packed-array member element | `pkg::z.words[IDX]` where `words` is a packed array member and `IDX` is constant | port range `[W-1:0]` | explicit cast `W'(x)` | generate bound |
| struct-typed parameter | `parameter pkg::t P = pkg::z; $bits(P.a)` | port range `[W-1:0]` | explicit cast `W'(x)` | generate bound |

Every family has a fixed-width point and a parameterized point. The
parameterized point uses two values that preserve the supported packed layout,
so the sidecar proves the width at each point. Every family also has a package
constant initialized with `'x` or `'z` in a width-only query row. Those rows
must produce the same width as the known-value row. A separate row places an
unrelated unsupported construct after the `$bits` declaration and must still
refuse through the existing loud boundary.

The rows are run through the approved extractor and ordinary loader. The
source differential uses Icarus Verilog 13.0 and the pinned Xcelium reference
simulator 24.03-s004. The harness prints the exact simulator versions for each
run. A planned command sequence is

```text
python3 extractors/sv/extract.py --top m --probe-points 'N=1;N=4' bits_tier_family.sv
TMPDIR=tmp python3 harness/sv/batch_receipt.py --cleanroom-dir cleanroom \
  --only bits_tier_family bits_package_repro bits_package_param_e
```

The receipt records the extractor commit, envelope hash, loader result, both
simulator version strings, and every source row. No oracle result is claimed by
this design note. A simulator disagreement is retained as a disagreement and
sent for review rather than resolved by selecting one output.

### Source-only pilot

Before loader work, temporary sources containing the direct member, nested
member, packed-array member element, struct-parameter, and x/z rows were
compiled and run directly with `iverilog -g2012` followed by `vvp`, and with
`/opt/cadence/installs/XCELIUM2403/tools/bin/64bit/xrun -sv -q`. The valid
packed-array declaration was
`typedef struct packed { logic [1:0][3:0] words; } array_t`. The direct-member,
packed-array-element, struct-parameter, and x/z rows agree at width 4 in both
simulators. The nested-member row is an oracle disagreement. Icarus prints
width 6 and warns that the nested port expects 6 bits, while Xcelium prints
width 4. The context pilot also uses each width as a port range, a size cast,
a generate bound, and a child-port parameter. Icarus prints `PASS 4 6 4`,
Xcelium prints `PASS 4 4 4`, and the extractor succeeds. The disagreement is
retained for audit and no nested-member loader answer is claimed.

The packed-array member row is the standard-supported shape and has no
simulator disagreement. A separate preliminary source used a post-type
dimension of a packed-struct element, which is an unpacked-member shape outside
this family. That source remains a boundary observation only.

A minimal nested matrix isolates the disagreement. For nested packed structs
with field widths 4, 4, and 2, Icarus Verilog 13.0 prints
`NESTED 6 6 6 6 6 6` for both the inner member and the inner member's field.
Xcelium 24.03-s004 prints `NESTED 4 4 2 4 4 2`. The Xcelium values follow the
self-determined member types in §7.2.1 and §20.6.2. This matrix is included in
the audit evidence as an Icarus oracle disagreement. The loader follows the
standard member type and records both simulator results.

## Audit package and acceptance

This is a loader change and requires audit before implementation lands. The
audit package must contain the neutral fixture sources, regenerated envelopes,
the exact Slang version, the extractor and loader diffs, the twelve-row matrix
plus parameter and x/z variants, and the complete simulator receipts. It must
include a conservativity run over the existing package and `$bits` corpus. All
previously admitted designs must retain byte-identical envelopes and loader
results. Existing refusal rows must retain their named refusal unless they are
one of the new package-member query rows.

The audit must check that the implementation invokes the existing member type
width helper and the existing `PType.width`/`coreMemTypeWidth` path, that no
value evaluation is used to answer `$bits`, and that unsupported aggregate
paths remain loud. The marker for the implementation handoff is
`BITS-TIER DESIGN READY <hash>`.

