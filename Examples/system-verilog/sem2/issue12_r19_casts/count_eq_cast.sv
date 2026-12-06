module count_eq_cast #(parameter int N = 5) (input logic [7:0] count, output logic y);
  localparam int W = $clog2(N+1);
  assign y = (count == W'(N));
endmodule
