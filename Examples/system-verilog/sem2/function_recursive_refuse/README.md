# Recursive automatic function refusal

This clean-room source uses a legal recursive automatic function with a
terminating base case. The canonical evaluator detects the recursive call in
the retained parser tree and refuses before execution with
`SubroutineSymbol:recursive`. IEEE 1800-2023 §13.4 permits the declaration,
but this finite activation evaluator has no recursive call-depth model yet.
The source receipt records the simulator rows separately.
