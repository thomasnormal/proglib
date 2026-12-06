module mixed_periodic_edge;
  logic clk = 1'b0;
  logic seen;

  always begin
    #1 clk = ~clk;
  end

  always @(posedge clk) begin
    seen = 1'b1;
    $display("edge");
  end
endmodule
