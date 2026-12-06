module mixed_comb_edge;
  logic clk = 1'b0;
  logic source = 1'b1;
  logic comb_value;
  logic seen;

  always_comb comb_value = source;

  always @(posedge clk) begin
    seen = comb_value;
    $display("seen=%0d", seen);
  end

  initial begin
    #1 clk = 1'b1;
  end
endmodule
