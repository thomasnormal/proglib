module cast_w0_refuse #(parameter int N = 5) (output logic [3:0] y);
  localparam int ZERO = 0;
  assign y = ZERO'(N);
endmodule
