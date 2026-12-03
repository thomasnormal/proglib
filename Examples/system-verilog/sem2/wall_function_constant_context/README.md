# Package function in a parameter constant context

This clean-room source uses an automatic package function with a local
variable and a bounded `for` loop to compute a packed output width in a module
parameter default. The parser envelope retains the function declaration and
statement list. The constant evaluator executes those statements under IEEE
1800-2023 §§11.6, 11.8, 13.4.3, and 26.2, so the ordinary loader reports
`WIDTH = 7` instead of stopping at `SubroutineSymbol:body`.

The receipt checks the uninitialized first observation and the first clocked
assignment. Icarus Verilog 13.0 and Xcelium 24.03-s004 agree on both rows.
