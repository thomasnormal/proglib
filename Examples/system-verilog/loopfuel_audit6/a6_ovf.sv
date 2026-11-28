// loopfuel-audit6: signed int bound 2147483647 + 1 wraps to INT_MIN, seven iterations
module a6_ovf (input logic clk, output logic [31:0] q);
  logic [31:0] c;
  always_ff @(posedge clk) begin
    c = 32'd0;
    for (int i = -2147483641; i > 2147483647 + 1; i--) c = c + 32'd1;
    q <= c;
  end
endmodule
