# String-parameter packed-width wall

Date: 2026-12-20

The neutral source `string_width_param.sv` uses a typed string parameter in a
packed output width and in a conditional generate guard.

```systemverilog
module string_width_param #(parameter string MODE = "on") (
    input logic a,
    output logic [(MODE == "on" ? 1 : 2)-1:0] y);
  assign y[0] = a;
  if (MODE != "on") begin : extra
    assign y[1] = 1'b0;
  end
endmodule
```

The approved Slang extractor accepts the source.  The ordinary
`load_design_sv2` command refuses at the defaults cross-check with this exact
message:

```
decl 'y': unbound parameter 'MODE'
```

The ordinary refusal census also reports the downstream canonical-instantiation
message:

```
generate if: unbound parameter 'MODE'
```

This is a loader/admission wall for binding a string parameter in a
dimension-dependent declaration and a conditional generate.  IEEE 1800-2023
§§6.20 and 7.4 govern parameters and packed dimensions, and §27.5 governs the
conditional generate.  The route must bind the string parameter consistently
in both places before admitting the design, without selecting a width or arm
from an unbound value.

The source rows were run with Icarus Verilog 13.0 and Xcelium 24.03-s004.
Both simulators produced the same rows for instances with `MODE="on"` and
`MODE="off"`:

```
a=0 y_on=0 y_off=00
a=1 y_on=1 y_off=01
a=x y_on=x y_off=0x
a=z y_on=z y_off=0z
```

No canonical-E output is claimed because admission stops at the named wall.
