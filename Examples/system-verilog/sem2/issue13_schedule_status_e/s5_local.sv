// t declared inside the block (static block-local variable)
module s5_local(input logic a, b, clk, output logic q);
  logic u;
  always_comb begin
    logic t;
    t = a ^ b;
    u = ~t;
  end
  always_ff @(posedge clk) q <= u;
endmodule
