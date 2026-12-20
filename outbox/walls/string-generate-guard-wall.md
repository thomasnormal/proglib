# String-parameter conditional-generate wall

Date: 2026-12-20

The neutral source `string_generate_guard.sv` selects one of two continuous
assignments with a conditional generate whose guard compares a typed string
parameter.

```systemverilog
module string_generate_guard #(parameter string MODE = "on") (
    input logic a,
    output logic y);
  if (MODE == "on") begin : enabled
    assign y = a;
  end else begin : disabled
    assign y = 1'b0;
  end
endmodule
```

The approved Slang extractor accepts the source.  The ordinary
`load_design_sv2` route cannot admit the generated design at its default point
and reports this exact message:

```
generate if: unbound parameter 'MODE'
```

This is a loader/admission wall for a string-valued parameter in a conditional
generate guard.  IEEE 1800-2023 §§6.16 and 6.20 define string data and
parameters, while §27.5 defines conditional generate elaboration.  The route
must retain the refusal until the guard evaluator binds and compares this
parameter without silently selecting an arm.

The source rows were run with Icarus Verilog 13.0 and Xcelium 24.03-s004.
Both simulators produced the same rows for instances with `MODE="on"` and
`MODE="off"`:

```
a=0 y_on=0 y_off=0
a=1 y_on=1 y_off=0
a=x y_on=x y_off=0
a=z y_on=z y_off=0
```

No canonical-E output is claimed because admission stops at the named wall.
