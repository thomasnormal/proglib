module kg_division #(parameter int K = 16, G = 4) (
  input logic [K-1:0] a,
  output logic [K-1:0] b
);
  assign b = a;
  localparam NG = K/G;
  for (genvar i = 0; i < NG; i++) begin : g
  end
endmodule
