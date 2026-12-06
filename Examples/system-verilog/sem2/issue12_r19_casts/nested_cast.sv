module nested_cast #(parameter int W = 4, parameter int V = 6)
  (input logic [7:0] a, output logic [15:0] y);
  assign y = W'(V'(a));
endmodule
