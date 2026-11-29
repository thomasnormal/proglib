// F3: a localparam reference remains an INT-class constant expression.
module o3_lparam (input logic clk, output logic [31:0] q);
  localparam int L = 2147483647;
  logic [31:0] c;
  always_ff @(posedge clk) begin
    c = 32'd0;
    for (int i = -2147483641; i > L + 1; i--) c = c + 32'd1;
    q <= c;
  end
endmodule
