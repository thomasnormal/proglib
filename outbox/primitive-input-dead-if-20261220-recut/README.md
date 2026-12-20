# Constant-folded dead `if` primitive-input fixture

The primitive-input startup admission predicate folds only source conditions
that `evalInt` can prove from literals. A false `if` arm contributes no write,
while a true arm contributes its write. A condition that is not a proven
constant remains conservative and contributes both arms.

Icarus 13.0 output is recorded verbatim in `icarus.out`. The expected rows are
`ROW y=0 a=x` for `dead_only`, `ROW y=0 a=x b=0` for `dead_if`, and
`ROW y=x a=x b=z` for `dead_if_xz`.
