# F3 user functions and tasks

This note defines the semantic boundary for user-defined subroutine calls on
the canonical E memory route. It follows IEEE 1800-2023 §§13.4, 13.4.1,
13.4.3, and 13.5. The call expression or call statement remains a parser
node. The semantics handles that node directly and does not inline a body into
its caller.

## Call-node meaning

The call node evaluates each actual argument in the order required by §13.5,
then creates the callee activation. An `input` argument is passed by value.
`inout` and `ref` arguments keep the source l-value identity and write back at
the point specified by §13.5. The implementation retains the argument mode in
the function or task declaration so a call cannot accidentally turn a value
argument into an alias.

An automatic function or task allocates a fresh activation record for every
call. Its formal arguments, return variable, and local declarations belong to
that record. A static subroutine retains its declared static locals between
calls. The return variable is the function's declared result object and the
call expression reads that object when the function completes. A task has no
result expression. Assignments to visible module variables and permitted
`inout` or `ref` formals are effects of the call and remain in the enclosing
state.

The runtime function case executes the retained statement list with the same
four-state expression and statement semantics used by the enclosing process.
`if`, `case`, blocking assignments, nonblocking assignments, bounded `for`,
`return`, and local declarations each keep their own AST node. A task may have
timing controls and can suspend according to §13.5. The zero-delay E route
admits the statement subset whose execution is represented by its current
state machine. A timing control, unsupported argument mode, or recursion that
cannot be shown within the route's finite call bound produces a named refusal
before an answer is returned.

Unknown and high-impedance argument bits stay four-state values. A branch or
case whose outcome depends on an unknown value is refused unless the existing
relational semantics has an explicit resolution for that node. The evaluator
does not choose the simulator's x-optimistic branch.

Constant functions use the constant-expression evaluator while elaborating a
parameter, localparam, generate bound, or type dimension. That path is
separate from runtime calls. It applies the constant-function restrictions in
§13.4.3 and refuses a body or effect outside that tier. A runtime call never
reuses the constant evaluator merely because its body is syntactically pure.

## Rows

The differential suite should include both Icarus Verilog 13.0 and Xcelium
24.03-s004 rows for the following source-shaped cases.

* A module-local automatic function with a local variable, a `case`, and a
  return value.
* The same function declared in a package and called from a module.
* A function with `for` and `if` statements, including zero and one iteration.
* A static function called twice to expose retained local state, alongside an
  automatic version whose locals reset on every call.
* `input`, `inout`, and `ref` arguments, including an indexed l-value and a
  four-state argument containing x and z bits.
* A task that performs blocking and nonblocking assignments and a task with a
  timing control. The zero-delay route must match the former and refuse the
  latter with its node and clause.
* A recursive function with a small terminating depth and a depth beyond the
  evaluator bound. The first row must match both simulators and the second must
  refuse loudly.
* Constant functions in parameter defaults, generate conditions, and type
  widths, including a body that is legal only for elaboration.

The plain `case` body is now admitted on canonical E. The clean-room
`Examples/system-verilog/sem2/function_case_runtime_e/` receipt exercises
exact matches, the default arm, and x/z arguments across six rows against
Icarus Verilog 13.0 and Xcelium 24.03-s004. `unique case` remains a named
refusal until its diagnostic side effects are represented in the source-shaped
function statement node.

Each row records the simulator version and distinguishes a value match from a
named refusal. No row is claimed without an oracle result.

## Conservativity

For every design admitted before F3, the new call evaluator has the same
observable state and refusal result as the expression-only evaluator. This is
proved by a theorem over the old admitted subset. The theorem covers calls
whose body is a single expression and calls with no side effects. Existing
unsupported bodies, timing controls, and unresolved argument modes remain
loud until their own semantic cases are implemented. The proof does not
rewrite a source call into a different AST and does not assert a result for a
call whose argument evaluation or scheduling is unresolved.

## Current wall measurement

The public OpenTitan census currently reports 10 modules with a
`CallExpression` wall and 3 with a module-member `SubroutineSymbol` wall.
The clean-room inventory contains 14 source-shaped fixtures with automatic
functions. Three existing fixtures already load and run through canonical E
with paired simulator agreement, while the remaining fixtures exercise
function bodies, local storage, argument modes, or retained call shapes that
remain outside the admitted subset.

The 2026-12-03 measurement used four additional neighbours. The direct call
in an `always_ff` body and a function with an initialized automatic local both
run on canonical E. The two-call expression reaches the named
`CallExpression:user-function` refusal. The reverse-bit function with a
combination of `always_comb` and `always_ff` reaches the existing time-zero or
pre-emptive scheduling refusal before function execution. Run2, E-core-0,
E-core-1, and the memory route retain their named profile boundaries. Icarus
Verilog 13.0 and Xcelium 24.03-s004 agree on the direct, initialized-local,
and two-call source rows. They disagree on the reverse-bit neighbour's
uninitialized output, so that row has no claimed match. The new
`function_loop_runtime_e` receipt adds six rows for a bounded function loop,
including x/z input values, with agreement from both pinned simulators.
The `function_two_calls_runtime_e` receipt adds five rows for two automatic
calls nested in one binary expression. Function-containing expression nodes
stay on the source-shaped evaluator recursively, so the calls are not lowered
into `Expr2`.
The `function_argument_mode_refuse` receipt records the remaining output and
`ref` formal boundary. Both pinned simulators provide two source rows where
their frontends accept the construct, while Icarus's frontend refusal is
reported explicitly for the output-formal source. The ordinary route names
`SubroutineSymbol:formal` in both cases.
The `automatic_function_call_clocked_e` receipt admits the loop-bodied 32-bit
reversal function on a clocked RHS at its default 32-bit destination. A
remeasurement on 2026-12-04 found that the older parameterized 8-bit
destination rows now stop at the deliberate
`Resize:target-narrower-than-expression` containment, while x/z arguments
through the bit-reversal body still reach `BitSel:base` in the E route. The
simulators define those rows, so the required narrower/wider destination and
x/z matrix is AUDIT-READY rather than a claimed agreement. Completing it
requires the width-aware target conversion and four-state bit-select semantics
in the frozen `CoreMemExec.lean`/`Param2.lean` files after Issue 13 lands.
The `function_recursive_refuse` receipt adds a legal self-calling function and
the named `SubroutineSymbol:recursive` refusal. Icarus Verilog 13.0 completes
three terminating known-input source rows. No Xcelium value is claimed for
the recursive source because the ordinary route refuses it before execution.

The next semantic slice will retain the parser's function declaration and call
nodes, allocate an automatic activation frame, bind input actuals by value,
execute the function body through the existing statement evaluator, and read
the declared return object on completion. The direct edge call, initialized
locals, plain `case`, bounded `for` body, and two calls in one expression now
have rows. Remaining rows cover x/z arguments in other expression contexts.
Output, `ref` copyback, and recursion stay named refusals until the
activation frame models aliasing and copyback.
The conservativity obligation compares the new evaluator with the existing
expression-only evaluator on its admitted single-expression, input-only
subset. No source call will be lowered into the caller.
