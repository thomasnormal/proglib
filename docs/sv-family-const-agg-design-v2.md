# Aggregate-typed constants and generate elaboration design v2

**CONST-AGG DESIGN READY**

This is a design-only revision after the rejection recorded in
`const-agg-design-816dbec039e1-audit/REPORT.txt`. It is based on public master
`c5b902d311654cc47dba3c1dd1f0c6a2f14f1eda`. No extractor or Lean implementation
is included. The approved parser remains Slang and every source construct stays
source-shaped until its own semantic case consumes it.

The family covers package and module aggregate constants, member and element
reads in constant expressions, assignment patterns under IEEE 1800-2023 §10.9,
and the conditional-generate selection boundary under §27.5. The declaration
initializer and initialized-variable rows are recorded here for the
multi-process-writer design. They are not admitted by this family.

## 1. One evaluator and one environment

The existing semantic aggregate definitions are `AggType`, `AggValue`,
`AggPattern`, `AggValue.read?`, `AggValue.write?`, and `AggStore` in
`LeanModels/Sv/Kernel/Aggregate.lean`. The parser-side metadata is `PAggType` in
`Param.lean`, and the ordinary constant routes are `evalAt`, `evalInt`,
`evalAssign`, `evalIntTarget`, and `instExpr2` in `Param.lean` and `Param2.lean`.
The current `PackageAggValue` and `packageAggReadAt` path is the duplicate that
the audit identified.

The implementation decision is that `AggValue` replaces `PackageAggValue`.
`IEnv.packageAggs` becomes one package-qualified table of `(AggType, AggValue)`
bindings. There is no second package-value store. During the migration,
`PackageAggValue` may have one private conversion definition used to preserve
old envelopes, but the loader calls that conversion once at ingestion and
stores only `AggValue`; no evaluator may call the old reader. The conversion is
checked bit-for-bit against each retained `resolved_bits` value and its width
and signedness.

Package and localparam binding use the existing declaration-order workers
`bindPackageParams` and `bindLocals`. For a typed aggregate, the binder first
builds the `AggType`, evaluates the parser-retained default through the one
constant expression evaluator, materializes an `AggValue`, and stores the
package-qualified binding. A module aggregate parameter override is forwarded
as that same `(AggType, AggValue)` pair into the child environment. It never
passes through the integer `args` table or through a copied parent declaration.

`evalAgg env expr` is the one new mutual route. Scalar leaves call the existing
`evalAt`/`evalVec` rules. `PExpr.aggregateMember`, `PExpr.packageAggElem`, and
the new assignment-pattern node call `AggValue.read?` or
`AggPattern.materialize` against the binding selected by the parser-qualified
root. `evalInt` and `evalSized` delegate to `evalAgg` when their expression is a
constant aggregate read, then convert the resulting scalar `Val` with their
existing signedness and width rules. `instExpr2` receives the same scalar read
through `evalAgg`; it does not have a package-specific branch. This makes
`$bits`, localparams, casts, and generate headers use one value/type binding.

The proof obligation for this seam is a correspondence theorem between the
new package binding and `AggStore.read?` on every retained path. A second
theorem states that a scalar expression read through `evalAgg` equals the
existing `evalAt` result when the expression has no aggregate path. These are
conservativity checks, not new semantics.

## 2. Exact aggregate type and packed dimensions

`PAggType.toAggType?` is the only parser-to-semantic type bridge. It is
extended to retain the distinction that the current bridge erases.

```text
AggArrayKind := packed | unpacked
AggType := scalar VType | struct fields | array AggArrayKind msb lsb elem
```

The existing `AggType.array` constructor is extended with the kind field. Its
current unpacked behavior is the `unpacked` case. A packed `PType.packed`
dimension becomes `array packed msb lsb` in source declaration order, with the
outermost dimension first and the final leaf at the scalar or struct element.
An unpacked `PAggType.array` becomes `array unpacked msb lsb` in the same order.
Nested dimensions therefore remain nested nodes, never a multiplied width or
an invented flat cell.

The bridge retains the declared labels and their order. For `[msb:lsb]`, the
source-order labels are `msb, msb-1, ... lsb` when `msb >= lsb`, and
`msb, msb+1, ... lsb` when `msb < lsb`. `AggType.inRange` checks membership and
the shared label-list definition supplies positional pattern order. A member
path consumes one `AggStep.index` per array node. A packed array element has
the exact self-determined element type and width required by §§7.2.1 and
11.5.1. No packed dimension is collapsed before the path is resolved.

The parser must retain `PAggType` for a package or module parameter whose
Slang type is a packed struct, packed union, or packed array. The existing
`PType` width remains the declaration-width metadata used by
`coreMemTypeWidth`. If the envelope has only a collapsed `PType` and no
source-shaped aggregate type, the loader refuses with
`AggregateType:metadata`, naming the declaration. It never reconstructs field
names or dimensions from a display string or from a flattened bit vector.

The positive packed-array row is therefore in scope only when the envelope
contains this retained dimension tree. Tagged aggregates, unsupported leaves,
and a dimension whose bound is not evaluable at the declaration point remain
loud refusals.

## 3. Parser-retained assignment patterns

The current `PExpr` has no assignment-pattern node, and
`aggregateDefault?` is insufficient because it stores only keyed scalar rows.
The extractor must retain Slang's assignment-pattern tree in a parser-owned
metadata type before the ordinary expression conversion.

```text
PPattern := value PExpr
          | positional (List PPattern)
          | keyed (List (String × PPattern)) (Option PPattern)
          | indexed (List (PExpr × PPattern)) (Option PPattern)
          | replicated PExpr PPattern
PExpr.assignmentPattern : PPattern
```

The node is emitted for positional, keyed, keyed-with-default, indexed, and
replicated forms exactly as Slang reports them. A `PPattern.value` remains a
source expression, so its constant value is obtained through `evalAgg` and the
existing scalar evaluator. It is never converted to an `LVec` at extraction.

`PPattern` maps one-for-one to the existing `AggPattern` constructors. The
existing `AggPattern.materialize` is extended recursively for nested struct and
array patterns. It applies §10.9 field and element order, defaults, and
replication. Missing fields receive `AggPattern.unknown` at their destination
type. Duplicate keys, unknown keys, out-of-range indices, wrong replication
counts, and a pattern whose destination type is absent are named refusals.
An expression with a signal read, effectful call, or unsupported constant
operator remains a refusal at its own parser node. No assignment pattern is
lowered into a concatenation or a list of scalar declarations.

The existing `AggPattern` materializer is therefore the one evaluator for all
four required forms. The audit rows are positional, keyed, keyed/default,
replicated, nested struct, and nested packed-array patterns, each with known,
x, and z scalar leaves where the source permits them.

A current-source parser probe, extracted from a lane-local copy with an
explicit `-o` path, confirms the migration seam. Slang reports the four source
forms as `SimpleAssignmentPatternExpression`,
`StructuredAssignmentPatternExpression` for keyed,
`StructuredAssignmentPatternExpression` with a default setter, and
`ReplicatedAssignmentPatternExpression`. The current envelope converts each to
`Concat` and marks it `assignment_pattern_lowered: true`, with
`source_pattern` retaining the Slang kind. That lowering is the representation
debt this design addresses. The implementation must retain the reported
pattern node and its setters before conversion, then feed the retained node to
`AggPattern.materialize`. Until that parser-owned representation exists, the
four forms remain loud `AssignmentPattern:*` refusals rather than being
accepted through the current concat fallback.

## 4. Conditional-generate diagnostic and selection boundary

The semantic side already selects a `genIf` arm in `GenItem.expand` before it
calls `expandScopedList` on that arm. The required proof is an equation for
the existing definition

```text
GenItem.expand env fuel (genIf cond thenB elseB)
  = expandScopedList env fuel thenB  when evalGenGuard env cond is nonzero
  = expandScopedList env fuel elseB  otherwise
```

with no recursive call on the unselected list. The corresponding test has
`c == 0` selecting an empty or valid then-arm and an invalid `a[c-1:0]` in the
else-arm, then reverses the selection at `c == 1`. The envelope must contain
both source-shaped arms so the concrete point can choose them. The invalid
range is inspected only if its arm is selected.

The remaining question is whether the current wall is Slang's diagnostic or
the extractor's eager walk. The current symbolic converter
`convert_generate_ifs` calls `convert_members_sym` on both elaborated arms
before `GenItem.expand`, so the measurement must distinguish these cases.
For each of the two sources, the audit harness records
`Compilation.getAllDiagnostics()` with diagnostic code and severity, the
elaborated `GenerateBlockSymbol` children, and the first `Unsupported` node in
the emitted envelope. If Slang has no error and the converter emits the
invalid-range refusal, the fix is an extractor walk correction that retains
the branch tree and defers point-sensitive range validation to selected-arm
expansion. If Slang emits an error, the code and severity are recorded first.
Only an analysis diagnostic in an explicit owned allow-list may accompany a
retained complete tree. Any parse or elaboration error, any unlisted error, or
evidence that Slang omitted the other branch remains a loud refusal. A blanket
diagnostic allowance is not permitted.

The acceptance rows require both selection points, a control with an unrelated
front-end error later in the file, and a source where the invalid range is in
the selected arm. The first two must load the valid arm without walking the
invalid one. The latter must refuse with the existing range diagnostic.

A current-source probe answers the boundary question. With a `for (c=0; c<N;
c++)` template whose `c==0` arm assigns `a[c]` and whose else arm contains
`a[c-1:0]`, extraction with `--probe-points 'N=1;N=2'` returns exit code 0,
reports no Slang diagnostic, and emits one `GenerateFor` containing both
source-shaped `GenerateIf` arms. The else body is already an
`Unsupported` node with `sv_kind` `ContinuousAssignSymbol:InvalidExpression`.
The census identifies the stage as `extractor`. This proves the current wall
is the extractor's eager branch conversion, not a Slang front-end diagnostic.
The loader correction must therefore retain the Slang arm syntax and defer the
range conversion until the selected concrete genvar arm is expanded. The
negative control keeps the invalid arm selected and must retain the named
refusal. No diagnostic allow-list entry is needed for this wall.

## 5. Four-state and dynamic indices

Constant aggregate paths use the existing `evalConstInt`/`evalInt` conversion
and never invent an integer from an `LVec` containing x or z. An index whose
evaluated bits are not all known returns the named refusal
`AggregateIndex:xz` at that index expression. This is a constant-tier boundary
under IEEE 1800-2023 §6.3.1. It is not a choice of one resolution, and the
value is not correlated with a fresh guessed value on a later read.

A known index outside the declared labels returns `AggregateIndex:range`.
Ascending and descending labels use the same `AggType.inRange` and label-list
definitions from section 2. A runtime dynamic index is outside this constant
family. It remains source-shaped for a later aggregate runtime relation and is
currently refused by the constant evaluator. The rows cover known indices at
both endpoints, one out-of-range index, a parameter index at two points, an
x index, a z index, and a dynamic signal index. The x/z and dynamic rows are
refusal rows with no value claimed.

## 6. Equations for every width consumer

The aggregate result is reused at each context through an existing equation.

* `$bits(e)` calls the existing `evalInt` system-call case. Its argument type
  is obtained by `AggType.resolve?` on the parser-retained path, and the
  resulting scalar width is returned as the existing 32-bit signed integer.
  The value of `e` is not evaluated.
* A localparam or package constant is bound in source order by
  `bindPackageParams` or `bindLocals`, using the existing `evalAssign` and
  `evalIntTarget` conversion. A later declaration sees the binding already in
  the environment. A missing earlier binding is a named refusal.
* A port range reuses `coreMemTypeWidth`, `PType.width`, and `PDim.width` for
  declaration dimensions. If a dimension expression reads a `$bits` result,
  its scalar integer is consumed by the existing `evalInt` path. No aggregate
  port-width conversion is added.
* An explicit size cast reuses `instExpr2` and the current `sizeCastVec` route
  after its width expression has been evaluated by `evalInt`. The existing
  resize, signedness, and four-state conversion rules decide the result.
  Aggregate constants do not receive a cast policy of their own.
* A generate condition reuses `evalGenGuard`. A generate-for bound reuses
  `genvarSeqExact` or `genvarSeq` with the existing fuel and parameter
  environment. The envelope retains one loop template and never unrolls it.
  A generate-local binding is installed only in the selected concrete scope.

Module overrides enter through the existing `bindParams` hierarchy path. An
aggregate override is carried as the one `(AggType, AggValue)` binding and is
not re-evaluated in the parent declaration scope. Package constants are bound
once in package scope and are immutable from module-instance overrides.

## Matrix and acceptance evidence

The audit packet contains neutral Slang sources, regenerated envelopes, and
rows against Icarus Verilog 13.0 and Xcelium 24.03-s004. Every row prints the
exact simulator versions. No oracle result is claimed by this design note.

| family | positive rows | refusal/control rows | contexts |
| --- | --- | --- | --- |
| package member and `$bits` | direct, nested, packed-array element, x/z-independent width | missing metadata, tagged aggregate | localparam, port width, cast width, generate bound |
| struct-typed parameter | forwarded default and override at two points | missing member, x/z index | same four contexts |
| array-typed parameter | ascending and descending constant elements | out-of-range, x/z, dynamic index | localparam, port width, cast, generate bound |
| assignment pattern | positional, keyed, keyed/default, replicated, nested | duplicate/unknown key, wrong shape, effectful leaf | package/localparam and parameter default |
| conditional generate | valid selected arm with invalid unselected arm | invalid selected arm, unrelated front-end error | generate-if and generate-for body |
| initialized declarations | routed to multi-writer design | aggregate initializer and always_ff writer | declaration/startup and clocked write |

The audit also checks that the current explicit-cast state is not silently
reopened by this family. The current source still records parameter-named and
aggregate explicit-cast boundaries in `docs/sv-refusals.md`. Issue 12 R26 is
not treated as closed until its accepted landing and current-source receipt
are visible. This design makes no cast change.

Acceptance requires the `PAggType`/`PType` bridge, one `AggValue` environment,
parser-retained `PPattern` forms, x/z refusal rows, the conditional-generate
diagnostic measurement, and the five consumer equations above to be present in
the audit package. The implementation remains gated on audit acceptance and
the master's build status.

