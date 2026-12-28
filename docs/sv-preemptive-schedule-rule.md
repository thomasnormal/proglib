# Public SystemVerilog refusal-family count table

Measured 2026-12-28 from `harness/sv/cases2.json`. A design is one distinct `example` value. Rows counts every case record carrying the refusal. This inventory is records-only and does not claim semantic ownership.

| refusal family | designs blocked | rows |
|---|---:|---:|
| `Schedule:preemptive` | 18 | 36 |
| `CallExpression` | 15 | 15 |
| `ArraySel:partial-overhang` | 13 | 28 |
| `AlwaysComb:self-read` | 11 | 11 |
| `Constant:untyped-width` | 9 | 37 |
| `ProceduralBlockSymbol:initialized-variable` | 8 | 14 |
| `Clock:source` | 8 | 10 |
| `PortConn:driver` | 8 | 9 |
| `AlwaysComb:alias-read` | 8 | 8 |
| `AssignmentExpression:target` | 8 | 8 |
| `ForLoopStatement` | 7 | 8 |
| `CallExpression:user-function` | 7 | 7 |
| `ProceduralBlockSymbol:Always` | 6 | 9 |
| `PortConn:net-width` | 6 | 8 |
| `PortConnection:unsized-xz` | 5 | 11 |
| `PortSymbol:net-z` | 5 | 7 |
| `T2:Initial` | 4 | 5 |
| `UnpackedDecl:memory` | 4 | 5 |
| `AlwaysPosedge:edge` | 4 | 4 |
| `Event:edge-blocking-race` | 4 | 4 |
| `PortSymbol:initialized-input` | 4 | 4 |
| `Constant:assignment-context` | 3 | 9 |
| `InstanceSymbol:override-untyped-width` | 3 | 8 |
| `Select:wide-index` | 3 | 7 |
| `non-literal initializer` | 3 | 5 |
| `CaseCheck:unique` | 3 | 4 |
| `Clock:data-read` | 3 | 3 |
| `ContinuousAssignSymbol:initialized-variable` | 3 | 3 |
| `SubroutineSymbol:body` | 3 | 3 |
| `NetSymbol:net-z` | 2 | 19 |
| `EnumValueSymbol:default-point-value` | 2 | 8 |
| `unrecoverable packed dimensions` | 2 | 8 |
| `ConversionExpression:default-point-fold` | 2 | 7 |
| `EnumValueSymbol:unsized-literal-member` | 2 | 5 |
| `Event:expression` | 2 | 4 |
| `Initial:runtime` | 2 | 4 |
| `InstanceSymbol:override-context` | 2 | 4 |
| `PortConn:signed-width` | 2 | 3 |
| `BinaryExpression:BinaryXnor` | 2 | 2 |
| `ContinuousAssignSymbol:InvalidExpression` | 2 | 2 |
| `ContinuousAssignSymbol:strength` | 2 | 2 |
| `ConversionExpression:Explicit` | 2 | 2 |
| `ElementSelectExpression:wide-index` | 2 | 2 |
| `Event:multiple-write` | 2 | 2 |
| `ForeverLoopStatement` | 2 | 2 |
| `GenerateFor:step` | 2 | 2 |
| `LocalDecl` | 2 | 2 |
| `PortSymbol:explicit-expression` | 2 | 2 |
| `RangeSelectExpression:query-label` | 2 | 2 |
| `SlangAnalysis:MultipleAlwaysAssigns` | 2 | 2 |
| `VariableSymbol:default-point-aggregate` | 2 | 2 |
| `int32 range` | 1 | 6 |
| `ConversionExpression:xz-literal-parametric` | 1 | 5 |
| `IntegerLiteral:unsized-xz-parametric` | 1 | 4 |
| `ConversionExpression:parameter-dependent-width` | 1 | 3 |
| `division by zero in a constant context` | 1 | 3 |
| `generate if: expression outside generate integer guards` | 1 | 3 |
| `AlwaysLatch:self-read` | 1 | 2 |
| `ElementSelect:default-point-index` | 1 | 2 |
| `Initializer:unsized-signed` | 1 | 2 |
| `InstanceArraySymbol:InstanceArray` | 1 | 2 |
| `Select:legacy-range` | 1 | 2 |
| `AlwaysPosedge:iff` | 1 | 1 |
| `AlwaysPosedge:reset-iff` | 1 | 1 |
| `ArraySel` | 1 | 1 |
| `BitSel:index` | 1 | 1 |
| `BlockStatement:JoinAll` | 1 | 1 |
| `BlockStatement:JoinAny` | 1 | 1 |
| `BlockStatement:JoinNone` | 1 | 1 |
| `CallExpression:unsized-xz-cast` | 1 | 1 |
| `Case:inside-width` | 1 | 1 |
| `Clock:edge` | 1 | 1 |
| `Clock:multiple` | 1 | 1 |
| `Clock:reset` | 1 | 1 |
| `ContinuousAssignSymbol:delay` | 1 | 1 |
| `ContinuousAssignSymbol:initialized-net` | 1 | 1 |
| `ConversionExpression:signed-constant` | 1 | 1 |
| `ConversionExpression:unsized-xz-constant` | 1 | 1 |
| `DisableForkStatement` | 1 | 1 |
| `DisableStatement` | 1 | 1 |
| `DoWhileLoopStatement` | 1 | 1 |
| `ElementSelectExpression:member-index` | 1 | 1 |
| `EmptyMemberSymbol:EmptyMember` | 1 | 1 |
| `Event:time-zero` | 1 | 1 |
| `ExpressionStatement:CallExpression` | 1 | 1 |
| `ForeachLoopStatement` | 1 | 1 |
| `GenvarRef:unsigned-extension` | 1 | 1 |
| `ImmediateAssertion:implicit-error` | 1 | 1 |
| `ImmediateAssertion:warning-action` | 1 | 1 |
| `Initializer:unsized-xz-element` | 1 | 1 |
| `InsideExpression:default-point` | 1 | 1 |
| `Instance:clock` | 1 | 1 |
| `InstanceSymbol:interface` | 1 | 1 |
| `IntegerLiteral:unsized-signed` | 1 | 1 |
| `InterfacePortSymbol:InterfacePort` | 1 | 1 |
| `IntraAssignment:publication-or-context` | 1 | 1 |
| `ModuleDefinition:elaboration` | 1 | 1 |
| `NetSymbol:Supply0` | 1 | 1 |
| `NetSymbol:Supply1` | 1 | 1 |
| `NetSymbol:Tri` | 1 | 1 |
| `NetSymbol:Tri0` | 1 | 1 |
| `NetSymbol:Tri1` | 1 | 1 |
| `NetSymbol:TriAnd` | 1 | 1 |
| `NetSymbol:TriOr` | 1 | 1 |
| `NetSymbol:TriReg` | 1 | 1 |
| `NetSymbol:UWire` | 1 | 1 |
| `NetSymbol:UserDefined` | 1 | 1 |
| `NetSymbol:WAnd` | 1 | 1 |
| `NetSymbol:WOr` | 1 | 1 |
| `NetSymbol:delay` | 1 | 1 |
| `NetSymbol:type` | 1 | 1 |
| `PackageParameter:signed-packed-aggregate-element` | 1 | 1 |
| `PartSel:base` | 1 | 1 |
| `PortConnection:Ref` | 1 | 1 |
| `PortConnection:default` | 1 | 1 |
| `PortConnection:initialized-variable` | 1 | 1 |
| `PortConnection:int-width` | 1 | 1 |
| `PortSymbol:InOut` | 1 | 1 |
| `PortSymbol:Ref` | 1 | 1 |
| `PortSymbol:type` | 1 | 1 |
| `ProceduralAssignStatement` | 1 | 1 |
| `ProceduralBlockSymbol:Final` | 1 | 1 |
| `ProceduralDeassignStatement` | 1 | 1 |
| `PropertySymbol:Property` | 1 | 1 |
| `RandCaseStatement` | 1 | 1 |
| `RangeSelectExpression:member-indexed` | 1 | 1 |
| `RepeatLoopStatement` | 1 | 1 |
| `Resize:signed` | 1 | 1 |
| `Resize:signed-width` | 1 | 1 |
| `Schedule:comb-source-order` | 1 | 1 |
| `Select:partial-overhang` | 1 | 1 |
| `SlangAnalysis:AlwaysWithoutTimingControl` | 1 | 1 |
| `SlangAnalysis:InputPortAssign` | 1 | 1 |
| `SlangAnalysis:MultipleContAssigns` | 1 | 1 |
| `SubroutineSymbol:Subroutine` | 1 | 1 |
| `SubroutineSymbol:formal` | 1 | 1 |
| `SubroutineSymbol:kind` | 1 | 1 |
| `SystemTask:readmemh:missing-file` | 1 | 1 |
| `TimedStatement:EventListControl` | 1 | 1 |
| `TimedStatement:ImplicitEventControl` | 1 | 1 |
| `UninstantiatedDefSymbol:ports` | 1 | 1 |
| `VariableSymbol:type` | 1 | 1 |
| `WaitForkStatement` | 1 | 1 |
| `WaitStatement` | 1 | 1 |
| `WhileLoopStatement` | 1 | 1 |
| `instantiate2: decl` | 1 | 1 |
| `x/z literal in a constant context` | 1 | 1 |

Largest family outside the already-assigned aggregate, suite, and depth-first lanes is `Schedule:preemptive` at 18 designs and 36 rows. It is the next family selected for rule-level review.

## Selected family rule

The largest family outside the already-assigned aggregate, suite, and depth-first lanes is
`Schedule:preemptive`.  This packet records the rule and the inventory.  It
does not widen admission or alter the executor.

IEEE 1800-2023 §4.7 is the nondeterminism rule for events in a simulation
region.  The scheduler wording is stated explicitly in the same standard
snapshot in `LeanModels/Sv/Scheduler.lean` at commit `7e742c0e9f7`:

> “The order of execution of events in the same region is nondeterministic.”
> (§4.6)

The companion active-region wording is:

> “The order of execution of events in the active region is nondeterministic.”
> (§4.9.4)

A legal schedule may therefore select either ready process at an active-region
choice point and may suspend one process before another runs.  Statement order
inside one sequential process remains fixed.  An NBA RHS is evaluated when the
assignment executes and its LHS update is an NBA-region event (§10.4.2), so an
NBA-only edge body does not publish an intermediate blocking write.

The current conservative `Schedule:preemptive` boundary follows that rule.  It
refuses when two parser-derived process summaries have a cross-process
read/write overlap or write/write overlap that can expose a blocking write
while the process is interleaved.  It admits the safe cases already represented
by the route, including NBA-only edge bodies and simple continuous assignments.
The access summaries are built from the approved parser AST.  No source text is
re-parsed and no schedule choice is silently fixed.

## Evidence and disposition

* Implementation rule: `LeanModels/Sv/PreemptGuard2.lean`,
  `Design2.preemptionReport`, snapshot `7e742c0e9f7`.
* Source-shaped memory rule: `LeanModels/Sv/MemPreemptGuard.lean`,
  `MemDesign2.memoryPreemptionReport`, snapshot `7e742c0e9f7`.
* Scheduler evidence: `Examples/system-verilog/scheduler_audit/`
  `scheduler_preemptive.receipt.md` and `unnecessary_refusals.md`.
* This is a records and rule packet.  The two measured over-refusal shapes
  remain listed for a later, separately audited admission proposal.  They do
  not justify weakening the §4.7 boundary in this packet.
