module cast_value #(parameter int N = 5)
  (output logic [$clog2(N+1)-1:0] y);
  localparam int W = $clog2(N+1);
  assign y = W'(N);
endmodule
