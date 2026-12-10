# C++ destructor and lifetime design

This note is a clause-first design item at public `origin/master`
`d4bf05e5862301453eb682c7c1c144e25b272151`. It changes no semantics and
keeps the destructor-bearing proof-surface row refused.

## Source definition and lifetime events

Clang's parser tree remains the definition. `CompoundStmt`, `DeclStmt`,
`VarDecl`, `CXXRecordDecl`, `CXXDestructorDecl`, `ReturnStmt`, `BreakStmt`,
`ContinueStmt`, `GotoStmt`, and `LabelStmt` are retained with parser identity
and child order. The semantics uses those nodes directly. A lowering view may
be introduced only after a refinement theorem proves it equivalent for every
permitted flow choice.

C++23 [basic.scope.block] gives each block a scope. [basic.life] starts an
automatic object's lifetime after initialization and ends it when execution
leaves the object's storage duration. [class.dtor] requires destruction of
automatic objects whose lifetime has begun, in reverse order of completion of
construction. [stmt.dcl] applies this rule to declarations in a block,
including declarations in a loop body and a `for` init-statement.

The statement result keeps a tagged flow value until its enclosing scope has
performed cleanup. A normal fallthrough closes the current scope. `return`,
`break`, `continue`, and `goto` first close every scope they leave, running
destructors in reverse construction order, then carry the same flow tag to the
target construct. A `goto` is admitted only when the target is parser-resolved
and the jump does not enter a scope that would bypass initialization, as
required by [stmt.dcl] and [stmt.goto].

## Constructor and destructor identity

`CXXConstructorDecl` and `CXXDestructorDecl` identities are joined by Clang
declaration identity. The record's fields and bases come from the parser's
structured type and layout observations. The model never chooses a
constructor or destructor by source spelling. Overload resolution, copy
elision, and implicit special members must arrive as parser evidence or remain
loud.

The first admitted lifetime profile should be a non-virtual record with scalar
fields, one user-provided destructor, no base classes, no reference members,
and no destructor call that can throw. The constructor and destructor body are
ordinary parser statements evaluated in the same object frame as the caller.
The profile is a sufficient boundary for the first theorem, not a claim about
general C++ object lifetime.

## Required refinement obligations

1. `enterScope` records each successfully initialized object and its
   destructor identity in construction order.
2. `leaveScope` runs the recorded destructors in reverse order and removes the
   bindings only after each destructor returns normally.
3. Every statement flow path calls `leaveScope` for each exited scope exactly
   once. A `continue` leaves the loop body scope before the next iteration,
   while a `break` also leaves the loop scope. A `return` leaves all active
   block and function scopes before publishing the result.
4. A destructor failure or unsupported destructor operation is a loud refusal
   carrying the parser-node identity. It is never converted into normal
   completion or silently dropped.
5. The theorem quantifies over every admissible constructor choice, copy
   elision choice, and external input. If two permitted choices produce
   different destructor output, a specification must permit both outputs or
   the row remains refused.

The existing C++ evaluator's `cleanups` and tagged flow cases are suitable
structural anchors. They do not yet establish the lifetime obligations above,
so the destructor row stays REFUSE. The next implementation slice, if
authorized, should add the scope ledger and prove cleanup for one scalar-field
record before admitting `return`, `break`, `continue`, or `goto` rows.

**CPP-DESTRUCTOR DESIGN READY 2026-12-10**
