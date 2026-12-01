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
