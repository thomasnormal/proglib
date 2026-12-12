# Package and default-parameter constants

This note defines the family for the wall named
`package/default-constant-differential`. It covers a package constant used by
an elaboration expression and a module or child-module default parameter whose
value is evaluated in more than one instance. The family is one loader problem
because both forms require the same parser-native constant expression, width,
signedness, and declaration-scope rules at the current parameter point.

The motivating wall is a real design whose two instances stop at a package
constant or default value that is different at each instance. The
parameter-width clean-room reproducer adds a parameter-sized localparam and
cast. The invalid-package-reference clean-room reproducer is a control for
loud unresolved-constant behavior. The family count is the eight real modules
reported in the 2026-12-06 wall proposal. That count must be remeasured from
the current real-design table after an implementation lands.

## Language contract

IEEE 1800-2023 §6.20.2 gives a parameter or localparam its declared type and
range, or the type of its final value when no type is declared. A package
constant is an elaboration constant in its package declaration scope. Package
items are made visible through package references and imports under §26.3.
A module instance receives its parameter values through the instance parameter
assignment rules in §23.2.2.3. A default is evaluated for that instance after
its preceding parameter bindings are available. An override in one instance
must not mutate the defaults or constants observed by a sibling instance.

Expression sizing follows §11.6 and assignment-context conversion follows
§11.8. A size cast follows §6.24.1. The operand of a size cast is
self-determined, then extended or truncated to the cast width. A width in a
cast, packed dimension, generate bound, port declaration, or localparam must
therefore be evaluated in the environment of the instance that uses it. The
package declaration's own width and signedness remain fixed. A package
constant is not silently recomputed using a child instance's parameter.

A constant function keeps its source-shaped body and follows §13.4.3. Its
automatic locals and references are evaluated in the scope that declares the
function. A call in a package initializer, a default, a localparam, or a
generate expression uses the same constant evaluator. The evaluator may
refuse an unsupported or unresolved expression, but it never substitutes a
32-bit approximation or a value from the default point.

## One loader architecture

The extractor retains parser nodes for package declarations, package
constants, function bodies, parameter defaults, type dimensions, size casts,
selects, and aggregate members. It does not lower a default into a literal or
rewrite a function body into a conditional expression.

The loader has one environment for each elaborated scope. It starts with the
package bindings and declaration-scope functions, then binds parameters in
declaration order. A child instance gets a fresh environment derived from its
parent's override values and the child's declaration metadata. The child
re-evaluates each default in that environment. No expression-result cache is
shared between instances unless its key includes the complete environment and
scope. Package constants are immutable bindings shared by reference.

The existing width-exact evaluator is the semantic centre. `ctype` and
`evalAt` determine self-determined width and signedness, `evalVec` preserves
four-state bits where the operation is modelled, and `evalAssign` applies the
surrounding assignment context. `PExpr.elabConst` evaluates constant-function
calls with the same evaluator. Package binding remains dependency ordered, and
a package constant that cannot be represented remains unbound with its reason.
A design is refused only when it reads that unbound value. This preserves the
parser's accepted package and avoids turning an unrelated module into a
refusal.

The declaration-scope rule is important for a function called from a generate
or child scope. The function reads constants from its declaring scope. A
caller-specific binding is used only for arguments and for parameters that the
language makes visible to that function. If the current envelope cannot
represent the distinction, the loader refuses the call by name.

The default-point parser metadata is a check, not the semantic source. At each
instance point, the loader compares the value, width, and signedness it
computed with the parser's resolved metadata for that point. A mismatch is a
loud cross-check failure. This catches stale default-point widths and prevents
an admitted value from being justified by a parser value copied from another
instance.

## Boundaries

The family admits package constants and defaults whose operations are already
modelled by the exact evaluator, including literals, arithmetic on known
operands, concatenation, replication, selects, aggregate members, explicit
size casts, and calls of supported pure constant functions. Four-state bits are
carried exactly for operations with a defined bit movement. An operation whose
meaning depends on an x or z operand remains a named refusal until its exact
semantics is implemented.

Packed member chains reached through an initial-state assignment are covered
by the clean-room receipt in
`Examples/system-verilog/sem2/packed_chain_constant_e/`. Its normal
`initialState` entry point returns `0`, matching Icarus Verilog 13.0 and
Xcelium 24.03-s004. A low-level pre-initial state seed is not a user-facing
receipt and must not be used as evidence for this family.

The family refuses unresolved names, dependency cycles, unsupported function
statements, recursion, dynamic or side-effecting calls, and dimensions whose
parser type tree was not retained. A package table is never dropped because
one member is unsupported. Each refused member stays visible with its parser
location and reason, and a module that does not read it can still load.

The implementation must not use a declaration-name width as a substitute for
an instantiated select width. This is the same context distinction that the
size-cast work uses. A selected packed element or part-select receives the
width resolved by the current `instLhs2`/type environment, while a whole
package or declaration value retains its declared width.

## Test plan before implementation

The test family will be added after this design note and before any semantic
change. Every source row is run through Slang, the ordinary E loader, Icarus
Verilog 13.0 (`s20250103-64-gdad78d525`), and Xcelium 24.03-s004. Rows include
known values, x and z inputs wherever the source permits them, two parameter
points, and two sibling instances with different overrides.

1. A fixed-width signed and unsigned package constant feeds two child default
   parameters. The siblings must keep the same package value while their
   default widths and derived port widths differ.
2. A package constant feeds a parent default, and the parent passes that value
   as a child override. The child must use the override at its own declaration
   width without changing the package binding.
3. A package constant and a module parameter occur together in a size cast,
   packed dimension, localparam, and generate bound. Each instance must use its
   own parameter point.
4. A package constant is initialized by a supported constant function with an
   automatic local and a loop. A second package constant depends on the first.
   Declaration order is intentionally opposite to dependency order.
5. A package constant has an unsupported initializer, and another module in the
   same file does not read it. The reader refuses with the named reason and the
   unrelated module loads.
6. A package dependency cycle is reported by the package names. No partial
   value is exposed to a module instance.
7. A default uses an explicit size cast around a signed and an unsigned
   operand, with widening and narrowing at two parameter points. The rows
   distinguish self-determined operand width from target width.
8. A packed aggregate or member select is used as a default. The expected
   width and signedness come from the parser's declared type at each point, and
   a shape outside the retained aggregate tier refuses loudly.

The ordinary receipt must print the simulator versions and the per-cycle
values. A recorded parser value is evidence for the cross-check only. It is
not an oracle result unless the source is also run through the pinned
simulator. A successful implementation will add the rows to the existing
batch receipt harness and include the clean-room sources in its audit packet.

## Relationship to adjacent work

The accepted hierarchical-package-constant candidate supplies the source-shaped
constant-function and child-scope machinery this family reuses. It does not
make a package constant instance-specific. The size-cast family supplies the
width and signedness rule reused at every parameter point. This family adds the
per-instance environment discipline, package immutability, dependency-order
cross-check, and sibling-differential rows. No second evaluator or alternate
hierarchy route is allowed.
