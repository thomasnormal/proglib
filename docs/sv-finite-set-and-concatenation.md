# Finite-set membership and concatenation expressions

This note scopes the ls-sv3 Ibex family for parser-native `inside` expressions
and concatenation expressions. The neutral rows contain a value expression
`state inside {IDLE, RUN}` and a sampled assertion with
`$onehot0({a,b,c,d})`. The two constructs share frontend and constant-item
work, but their runtime meanings remain separate cases in the canonical E
semantics.

## Language contract

IEEE 1800-2023 §11.4.13 defines the `inside` operator. The subject is compared
with every item in the finite set. An integral item uses wildcard equality
(`==?`), and an inclusive range item matches between its two bounds. The result
is the logical OR of the item matches. The item width and the subject width are
resolved by the expression sizing rules before comparison. Four-state behavior
comes from the wildcard comparison itself. X and Z in a wildcard item have the
specified wildcard role, while an unknown subject bit is preserved according to
the comparison result. No simulator-specific x optimism is selected.

IEEE 1800-2023 §11.4.12 defines integral concatenation. Parts are evaluated in
source order, each part is self-determined, and the result is the packed vector
formed by placing the first part at the most-significant end. A concatenation
has no implicit context width around its parts. An empty concatenation and a
part whose type or width cannot be retained are named refusals.

The sampled assertion row uses the assertion grammar's concatenation node. Its
meaning is supplied by the existing SVA expression semantics and the
`$onehot0` system function. It must not be rewritten into an ordinary boolean
or a different sequence node during ingestion.

## One AST and evaluator path

The extractor retains `InsideExpression` with one subject and an ordered list
of item nodes. Each item is either an expression or a source-shaped inclusive
range. It also retains ordinary `ConcatenationExpression` parts and SVA
concatenation parts. The loader resolves item widths at the current parameter
point, using the existing `ctype`/`evalAt` and four-state vector machinery.

Canonical E evaluates a finite set by folding the existing wildcard-equality
relation over the retained items. It evaluates every item needed by the
language's membership rule and preserves the correlation of one subject value
across all comparisons. Concatenation uses the existing vector concatenation
operation. No text parsing, list-to-boolean rewrite, or lowering to a chain of
`if` expressions is permitted.

The default-point and parameterized paths share these definitions. A fixed
width row and an Ibex parameterized row must either use the same point-aware
width calculation or refuse with a named diagnostic. The parser's resolved
metadata is a cross-check at that point, never a replacement for the semantic
expression.

## Refusal boundary

The first implementation admits integral subjects and integral literal,
parameter, select, and inclusive-range items whose widths are known at the
current point. It refuses non-integral items, effectful or unsupported item
expressions, dynamic ranges, unknown type widths, and any SVA construct whose
sampled timing is not already represented. A refusal names the parser node and
keeps the source envelope intact.

An unsupported item must not be dropped from the set. A dropped item changes a
membership result and is a wrong answer. If one item cannot be evaluated, the
whole `inside` expression refuses. If a concatenation part cannot be retained,
the whole concatenation refuses. Existing ordinary concatenation rows retain
their current behavior while the new family is added.

## Differential rows before implementation

Each source row runs through Slang, ordinary E, Icarus Verilog 13.0
(`s20250103-64-gdad78d525`), and Xcelium 24.03-s004. The receipt prints both
simulator versions and per-row values. It includes known values, x and z in the
subject, x and z in wildcard items where legal, first-cycle defaults, and two
parameter points.

1. Plain `inside` with scalar and packed-vector literals, including a no-match
   row and an x/z subject row.
2. Inclusive ranges with ascending and descending bounds, boundary values,
   values outside the range, and an unknown bound that must refuse if its
   interpretation is not modelled.
3. A parameter-sized subject and item set at two widths. The same source AST
   must produce point-specific widths without using the default-point width.
4. A package constant and a parameter in membership items. This row exercises
   the package/default-constant family without creating a second evaluator.
5. A plain concatenation with mixed one-bit and packed parts, nested source
   parentheses, and x/z bits. Expected bits are checked at the MSB and LSB
   ends, not only through an integer rendering.
6. `$onehot0({a,b,c,d})` in a sampled assertion, with all-zero, one-hot,
   multi-hot, x, and z rows. The assertion row is retained as SVA syntax and
   is compared with the simulator's assertion result.
7. Negative controls for an unsupported item, a non-integral item, and a
   dynamic range. Each control must remain a named refusal on the ordinary
   route and still have a source-simulator result recorded when the simulator
   accepts it.

The ordinary receipt counts a row only when E and both pinned simulators agree.
A source parser refusal is recorded separately and never used as an oracle
value.

## Ownership and audit

The aggregate-constant work already owns assignment patterns and package
constant evaluation. This family reuses those definitions and adds the
parser-native finite-set node and the SVA concatenation row. Any change to a
trusted definition or to a constructor requires an audit and the farm
no-new-failures gate. A tests-only receipt or a loud refusal can land without a
semantic audit after the focused build and privacy checks pass.
