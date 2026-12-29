# Default-clock SVA AST refusal receipt

This source-shaped fixture exercises a concurrent assertion whose clock is
provided by a `default clocking` declaration. Slang accepts the source and
retains the assertion metadata. The empty default clocking declaration is
inert and admitted, but the `sv-0.2` envelope has no structured property AST
and records `clock: null`. Canonical E therefore refuses the
property through `SvaContract.ofProperty` with the exact status `SVA property
'p_default': missing structured Slang AST` rather than guessing the default
clock or evaluating a source-text property.

No simulator oracle result is claimed for the assertion semantics in this
packet; the receipt checks only the parser-shaped envelope and the canonical
refusal.
