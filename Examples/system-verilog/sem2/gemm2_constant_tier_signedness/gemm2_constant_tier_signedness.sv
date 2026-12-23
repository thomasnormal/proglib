module m #(parameter int p = 2, parameter int q = 1) (
  input logic [((p + q + 5 > 10) ? p + q + 5 : 10)-1:0] a
);
endmodule
