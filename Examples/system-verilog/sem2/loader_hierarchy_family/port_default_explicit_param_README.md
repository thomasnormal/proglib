# Explicit-empty parameterized port defaults

IEEE 1800-2023 §§23.2.2.4 and 23.3.2 require an omitted or explicitly empty
input connection to use the child port default in the child instance's
parameter scope. The reduced `parameterized_empty` instance uses `.p()` with
`D=0`. The `port_default_alternating` module has 40 child instances, alternating
explicit `.p()` and omitted connections, with alternating `D=0` and `D=1`.

Both Icarus Verilog 13.0 and Xcelium 26.09-s001 report

```
ROWS y_omitted=1 y_empty=1 y_param=0 y_param_empty=0 y_alternating=1010101010101010101010101010101010101010
```

The loader envelope must carry each resolved child default through the ordinary
constant-connection path. An unresolved child `ParamRef` is a refusal bug for
this defined case.
