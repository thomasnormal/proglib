# C++ statement-family design

This note records the semantics boundary for the five C++ proof-surface rows
at public `origin/master` `5f1ad600ecb41181cbb2a82927ef512d86ecfbeb`. It is a
design item only. It changes no evaluator or extractor code.

## One source of statement meaning

Clang's parser tree remains the definition. The extractor retains the node
kind, source identity, child order, and parser-provided type and declaration
evidence. Lean does not parse a source spelling a second time and does not
lower a C++ tree into an untrusted control-flow intermediate representation.
The C statement cases in `LeanModels/C/C23/Stmt.lean` are the reference cases
for shared Clang statement nodes. C++ admission must reuse those cases through
the shared node vocabulary where the node has the same C++23 meaning. C++-only
class, lifetime, and overload nodes remain explicit C++ nodes with their own
cases. A conversion that loses a parser node or scope boundary is a refusal,
not an implicit desugaring.

The current C++ callable view in `LeanModels/Cpp/Callable.lean` is an
admission boundary, not a second language definition. Its `whileLoop`,
`forLoop`, `break_`, `continue_`, `goto_`, `return_`, `block`, and `cleanups`
constructors retain the source structure needed by the eventual shared
semantics. The first implementation slices should therefore move evidence and
node coverage into the shared representation before adding new evaluator
shortcuts.

## Clause-first rules

| family | C++23 rule and parser nodes | state and flow obligations | refusal boundary |
| --- | --- | --- | --- |
| `while` with `break`, `continue`, and `return` | [stmt.iter] `while` evaluates its condition before each iteration. `CompoundStmt`, `WhileStmt`, `BreakStmt`, `ContinueStmt`, and `ReturnStmt` are retained in source order. | The loop consumes the condition result, runs the body, maps `continue` to the next condition, maps `break` to normal completion, and propagates `return` unchanged through every enclosing statement and cleanup scope. The body is evaluated once per permitted fuel step. | A missing condition, malformed body, or control transfer whose target cannot be represented is loud. No fixed iteration count or selected scheduling choice is admitted. |
| `for` with an init-scope object | [stmt.iter] `for` has an init-statement, condition, iteration expression, and body. [stmt.dcl] gives the init-statement's block scope and destruction at loop exit. Clang `ForStmt`, `DeclStmt`, `VarDecl`, and the child expression nodes are kept. | Enter the loop scope before the init-statement. Evaluate init once, test before each iteration, evaluate the body, apply `continue` to the iteration expression, then retest. Destroy objects whose lifetime ends at loop-scope exit on normal exit, `break`, `return`, `goto`, and exceptional refusal paths represented by the model. | A declaration whose type, initializer, or destruction is not represented is refused before execution. The object cannot leak into the enclosing scope and the initializer cannot be re-run per iteration. |
| `&&` and `||` with effects on both sides | [expr.log.and] and [expr.log.or] evaluate the left operand first. The right operand is conditionally unevaluated. [intro.execution] supplies the sequencing relation between the left and right evaluations. Clang `BinaryOperator` with logical opcode and its operand nodes are retained. | Evaluate the left expression exactly once, preserve its effects, and evaluate the right expression only on the clause-prescribed truth path. The out-state is the state after the selected path. Any effect in the skipped operand is absent. A proof must quantify over every admissible external input and call result while preserving this fixed order. | An operand with an unsupported effect, call, conversion, or value category is refused at that operand. The implementation must not evaluate both operands and must not model the operator as an unsequenced binary operation. |
| by-value class argument with copy and move constructors | [class.copy.ctor], [class.copy.assign], [class.temporary], and [expr.call] determine initialization of a by-value parameter and permitted copy-elision cases. Clang `CXXRecordDecl`, `CXXConstructorDecl`, `CXXConstructExpr`, `CXXBindTemporaryExpr`, `MaterializeTemporaryExpr`, `ParmVarDecl`, and `CallExpr` are retained. | Construct the argument object, apply the selected copy/move initialization rule, enter a distinct parameter object, run the callee, then destroy temporaries and the parameter in the specified reverse lifetime order. Copy elision is an explicit permitted case whose observable constructor effects must be accounted for, never guessed from one compiler run. | A record with an unrepresented base, field, constructor overload, destructor, reference member, or aliasing-sensitive operation is refused. A by-value parameter is never treated as an integer or as a borrowed caller object. |
| destructor-bearing block with `return`, `break`, `continue`, and `goto` | [stmt.dcl] and [class.dtor] require destruction of automatic objects on every exit from their scope. [stmt.jump] describes the transfer rules for `return`, `break`, `continue`, and `goto`; [class.temporary] covers temporary lifetime. Clang `CompoundStmt`, `DeclStmt`, `VarDecl`, `CXXDestructorDecl`, `ReturnStmt`, `BreakStmt`, `ContinueStmt`, `GotoStmt`, and `LabelStmt` are retained. | Every transfer first runs the destructors for scopes it leaves, in reverse construction order, then continues the transfer. A `goto` is admitted only when its target and the crossed-scope lifetime checks are represented. The flow result remains tagged until the enclosing construct consumes it. | User-provided or otherwise unrepresented destruction, a jump into a scope that would bypass initialization, or a target outside the retained function body is a loud refusal. Returning a value before cleanup is not an allowed shortcut. |

These rules make the observable state include object identity, lifetime, and
side effects. A theorem about a loop or expression must hold for every
permitted input and control-flow resolution. Where C++ leaves a choice such as
copy elision open, the model admits every standard-permitted choice and the
specification must be invariant across them. A single compiler's chosen copy
or move trace is evidence for a differential row, not the language definition.

## Refinement and implementation order

No shared type change is required for the design item. The next slices should
land in this order.

1. Reuse the shared `Flow`-shaped statement cases for `while`, `for`, and the
   four exits. Prove that loop scope entry, iteration, and exit cleanup agree
   with the source-node evaluator.
2. Add the logical-operator case and its refinement lemma. The first lowering
   lemma is the short-circuit `&&` rule, with an explicit skipped-right-state
   theorem. `||` follows by the same shared expression case.
3. Add class construction and destruction as lifetime transitions over the
   existing object store. Copy and move constructors are selected from the
   retained Clang nodes, and permitted elision is represented as a relation.
4. Admit the five rows one at a time. Each slice must include fresh Clang
   21.1.8 and GCC native runs at O0 and O2, the sanitizer run, the exact
   model result, and any refusal rows. A row is MATCH only after all of the
   repository's MATCH conditions hold.

The existing five-row battery remains a wall table. It is not evidence that a
construct is undefined or that a refusal is semantically correct. Each future
admission must add the parser-node combinations and the corresponding
differential rows to the permanent battery.

The source-derived local-declaration battery now includes three `for` init-scope
rows: normal exit after `break`, a `continue` path, and a loop-body `return`.
Each row is parsed from unchanged C++ by Clang 21.1.8, checked at `-O0` and
`-O2` with UBSan enabled, and evaluated through the callable object frame. The
Lean checks require the final scope stack to be empty and every parameter/init
object to be ended, so these rows cover the loop-scope cleanup boundary rather
than only the returned scalar.

The same battery also covers a declaration inside a `while` body on `break`,
`continue`, and `return`. These rows keep the declaration in the source-shaped
body block; they do not lower it into a loop-carried value.

The corresponding `do` body rows are present for all three exits as well, so
the cleanup checks cover pre-test and post-test loop forms without changing the
source node shape.

**CPP-STMT DESIGN READY 2026-12-09**
