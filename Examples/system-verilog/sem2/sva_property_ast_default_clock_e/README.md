# Default-clock SVA AST admission receipt

This source-shaped fixture exercises a concurrent assertion whose clock is
provided by a `default clocking` declaration. The approved Slang extractor
resolves that parser-native `ClockingBlockSymbol` event and retains the
property AST with `clock: "clk"`; canonical E accepts it through
`SvaContract.ofProperty` without guessing from source text.

No simulator oracle result is claimed for the assertion semantics in this
packet; the receipt checks only the parser-shaped envelope and canonical
contract admission.
