module signed_results(input logic signed [3:0] a, b,
                      input logic [1:0] n,
                      output logic [3:0] lt, ge, eq, ceq, negated, both, either,
                      output logic [7:0] power, shifted);
  assign lt = a < b;
  assign ge = a >= b;
  assign eq = a == b;
  assign ceq = a === b;
  assign negated = !a;
  assign both = a && b;
  assign either = a || b;
  assign power = a ** n;
  assign shifted = a << n;
endmodule
