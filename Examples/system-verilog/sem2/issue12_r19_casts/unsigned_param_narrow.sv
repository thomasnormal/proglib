module unsigned_param_narrow #(parameter int unsigned N = 5, parameter int unsigned M = 13)
  (output logic [7:0] y);
  localparam int W = $clog2(N+1);
  assign y = W'(M);
endmodule
