// Issue 13 schedule battery (r3 audit (clean-room)): the docstring counterexample t10d: initialState y=1, initialStateOnePass y=x; the T0 order of the assign and the @* is open (implicit-start)
module a56_t10d_assign_star(input logic a, output logic y, w);
  assign w = 1'b1;
  always @* y = w;
endmodule
