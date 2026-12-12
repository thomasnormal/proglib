module concat_expression_e (
  input logic [1:0] a,
  input logic b,
  input logic [2:0] c,
  output logic [5:0] y
);
  assign y = {a, b, c};
endmodule
