# Generate-if package constant-function chain wall

Date: 2026-12-20

The neutral source `generate_chain.sv` selects a generate branch through a
constant function whose value depends on a package localparam chain.

```systemverilog
package base_pkg;
  parameter int ROWS = 8;
endpackage

package geom_pkg;
  localparam int ROWS = base_pkg::ROWS;
  function automatic bit legal(input int r);
    localparam int SHIFT = $clog2(ROWS);
    legal = (r >= 1) && (r <= ROWS) && ((1 << SHIFT) >= ROWS);
  endfunction
endpackage

module generate_chain(input logic a, output logic y);
  if (geom_pkg::legal(4)) begin : good
    assign y = a;
  end else begin : bad
    assign y = 1'b0;
  end
endmodule
```

The approved Slang extractor accepts the source and `load_design_sv2` builds
its source-shaped design.  The ordinary refusal census reports this exact
canonical-E boundary:

```
generate if: constant function 'geom_pkg::legal': package-scoped parameter 'geom_pkg::SHIFT'
```

The canonical-E runner reaches the same refusal during instantiation:

```
ERROR: instantiateE2: generate if: constant function 'geom_pkg::legal': package-scoped parameter 'geom_pkg::SHIFT'
```

IEEE 1800-2023 §§27.1, 27.2, and 27.5 require generate conditions to be
constant expressions and permit constant functions to use package-scoped
constants.  The ordinary route refuses until this package/localparam chain is
bound in the constant-function evaluator.  No design rewrite or folded branch
is used to bypass the wall.

The source was compiled and run with both pinned simulators using rows for
`a=0`, `a=1`, `a=x`, and `a=z`.  The tools reported their own versions.

Icarus Verilog 13.0 (`s20250103-64-gdad78d525`) produced:

```
a=0 y=0
a=1 y=1
a=x y=x
a=z y=z
```

Xcelium 24.03-s004 produced the same rows:

```
a=0 y=0
a=1 y=1
a=x y=x
a=z y=z
```

No canonical-E result is claimed because admission stops at the named wall.
