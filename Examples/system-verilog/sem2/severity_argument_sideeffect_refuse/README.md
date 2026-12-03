# Severity-task argument refusal

The source is legal SystemVerilog and both pinned simulators evaluate the
`$error` argument, including the side effect in `emit`.  The ordinary route
retains that argument as a parser-shaped expression and refuses the design with
`SysCall:$error:arguments` until severity-task argument evaluation is modeled.
