module typedef_param_cast #(parameter int N = 5)
  (output logic [7:0] y);
  localparam int W = $clog2(N+1);
  typedef logic [W-1:0] w_t;
  assign y = w_t'(N);
endmodule
