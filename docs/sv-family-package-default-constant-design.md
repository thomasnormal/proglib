# Package and default-constant differential family

This family covers a loader boundary where a package constant or a module
parameter default is elaborated in the wrong scope or at the wrong parameter
point. The current real-code proposal has two clean-room forms. A
parameter-sized cast in a localparam is the existing parameter-dependent
explicit-cast family. An unresolved package-qualified localparam is the
existing package/default differential boundary. This document defines the
shared architecture before either family is extended.

## Language contract

IEEE 1800-2023 §6.20 defines parameter and localparam declarations. A module
parameter default is evaluated in the module declaration scope and is used
again at each module instance that does not override that parameter. Earlier
parameter bindings are visible to later defaults. A parameter override changes
the instance's parameter environment, so a default depending on that
parameter must be evaluated at that instance point.

IEEE 1800-2023 §§23.2.2 and 23.3 define module instantiation and parameter
passing. A child instance receives the values selected by its parent
connection. The child then evaluates its own remaining defaults in the child
declaration scope. A parent default or a child default is never frozen to the
top module's default point.

IEEE 1800-2023 §26 defines packages and package imports. A package constant is
owned by the package scope. A package-qualified read resolves the package
binding, which is elaborated once for that package compilation scope. It must
not read a module-instance parameter through an accidental ambient environment.
An unresolved package name or member remains a named loader refusal.

IEEE 1800-2023 §§11.2, 11.6, and 11.8 govern constant expressions, expression
self-determined widths, and assignment-like conversion. A parameter-sized cast
keeps its parser expression as its width. Its width is evaluated at the
instance point where the cast is used. A width observed only at the extractor's
default point is metadata, not the semantic width for another instance.

IEEE 1800-2023 §13.4.3 governs constant functions. A function call in a
constant expression executes in the function's declaring scope with an
activation-local formal environment. A package function may read package
constants and its formals. It may not capture a module parameter from the
caller by name.

## One loader architecture

The envelope retains parser-native package, module, parameter, localparam,
function, and instance nodes. Ingestion does not substitute a default value,
inline a function, or lower a parameter expression into a literal.

The loader uses one `IEnv` per declaration scope and per concrete instance
point.

1. Bind package enums and package constants in package declaration order.
   Package bindings are carried as package-qualified values and are independent
   of module instance arguments.
2. Bind a module's parameters in declaration order. An explicit instance
   override is bound first. A missing override evaluates that parameter's
   parser-native default in the current module scope using the earlier bindings.
3. Bind module localparams in declaration order in that same concrete scope.
   Constant functions use the module's parser-retained function table, and a
   package function resolves its own declaring scope.
4. Evaluate packed dimensions, generate conditions, and parameter-sized casts
   after those bindings exist. The width expression remains source-shaped and
   is evaluated against this point's environment.
5. For a child instance, evaluate the child parameter overrides in the parent
   environment, then enter a new child environment and repeat steps 1 through
   4. A hierarchy merge may substitute the child at its concrete point, but it
   must not reintroduce the child declaration's function table into the merged
   parent scope after child widths are closed.

Slang `resolved` fields remain an ingestion differential check. They verify the
parser's result at each recorded point. They never become a global value cache
for later instance points.

## Refusal boundaries

The family remains loud at these boundaries.

| shape | required result |
|---|---|
| missing package or package member | named unresolved package/member refusal |
| package-qualified value with an unresolved or invalid parser node | named `InvalidExpression` or package-qualified constant refusal |
| package constant that reads a module-instance parameter | declaration-scope refusal naming the captured parameter |
| parameter-sized cast whose width is frozen to the default point | refuse with a named parameter-dependent-width diagnostic until the symbolic width path is verified |
| package aggregate or dynamic package member outside the admitted aggregate tier | named aggregate refusal |
| recursive or unsupported constant function | named constant-function refusal |
| stale envelope metadata at a concrete probe point | cross-check refusal naming the point and field |

No refusal is replaced by a value copied from another instance or simulator.

## Differential family battery

Every source is extracted with the approved Slang frontend in IEEE 1800-2023
mode. The ordinary route and both pinned simulators run the same source-shaped
stimulus.

| row family | parameter points | required observations |
|---|---|---|
| package constant shared by two module instances | default and one override | both instances see the package value, with no cross-instance capture |
| module default depending on an earlier parameter | N=1, N=4, and an explicit override | each point has its own width and value |
| package function in a localparam default | N=1 and N=4 | constant-function result and all port widths match both simulators |
| parameter-sized cast in a localparam | widths 1, 2, 4, and 8 | cast width follows the symbolic parameter expression |
| missing package/member | parser diagnostic and retained envelope | ordinary loader refuses by name; no source value is claimed |
| package/default differential across a child hierarchy | parent default, child override, and child default | child defaults use the child scope and concrete forwarded value |
| x/z input rows around the resulting width | every admitted parameter point | unknown inputs remain unknown under both simulator rows |

The battery must include a source row where the two instances have different
parameter widths. A single default-point run cannot establish this family.

## Proof and conservativity obligations

The implementation must expose one scope-aware environment construction used by
flat and hierarchical instantiation. The audit checks the following.

- Package-only designs retain their existing package-value results.
- Instance-free module designs retain the prior `instantiate2` result when no
  function or parameter-dependent width is present.
- Child defaults are evaluated once at the child point and are not re-evaluated
  from the merged parent declaration list.
- Parameter-dependent casts agree with the retained evaluator wherever the
  width is fixed at the point, and refuse the unresolved width class rather
  than selecting the extractor's default width.
- The parser-native function body remains unchanged and is executed by the
  constant-function evaluator in its declaring scope.
- Every changed legal row has an oracle result from both pinned simulators.
  A simulator syntax or elaboration rejection is recorded as a refusal and is
  never copied into the other simulator column.

The hierarchical package-function implementation and its proof repair have
now landed through the audit-approved commits `0cbb9e065` and `bf855e721`.
Further extensions of this family remain separate audit packages.

## Proposal boundary classification

The two clean-room reproducers for the current real-design wall are instances
of this family rather than separate loader architectures.

* `fifo_width.sv` binds a module parameter `DEPTH`, derives `PTR_W`, and uses
  `PTR_W'(...)` in a localparam. This is the parameter-dependent explicit-cast
  form in the shared family. The cast retains the parser expression for its
  width and is evaluated after the concrete module parameter environment is
  bound. A width observed at the extractor's default point is never reused as
  the width at another instance point.
* `const_invalid.sv` uses an unresolved package-qualified name in a localparam.
  This is the unresolved package/default form. The parser envelope is retained
  when diagnostics are allowed, and the ordinary loader reports the named
  unresolved expression at the constant-context boundary. It does not import a
  value from a package or from another instance.

The first form shares the source-shaped width path with the size-cast work in
the general SystemVerilog lane. The second form shares declaration-scope
resolution with the audited hierarchical package-constant-function candidate.
Both forms therefore use the one scope-aware environment described above. No
semantic patch is implied by this classification. Any extension that admits a
previously refused constant expression remains its own audit package with
rows at at least two concrete parameter points and both pinned simulators.
