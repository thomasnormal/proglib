# C variable-length array bound expressions

C23 §6.7.7.3 evaluates a variable-length array bound once at the
declaration. The bound must be positive. The approved Clang record-layout
plugin now carries a parser-owned `bound_expr` payload on each VLA object,
including its node kind and parser type. A direct declaration reference also
retains the existing declaration-identity observation used to load the bound
value from the current environment.

The C envelope parses the payload into the dedicated `VlaBound` AST. A bound
shape whose child nodes are not emitted by the plugin remains a loud refusal.
The evaluator therefore does not infer a bound from a type spelling or
evaluate a partial expression. It evaluates carried literals, declaration
references, arithmetic, assignments, and increment/decrement side effects
once at the declaration. Calls remain refused until their bound-call effects
are modelled. A non-positive value is reported as undefined behavior.

CPP-DESIGN READY vla-bound-payload daa59508f
