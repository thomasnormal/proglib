// Out-of-range constant labels in nonblocking writes (always_ff): no effect (11.5.1).
module pea_oor_ff (input logic clk, input logic [3:0] d, output logic [7:0] q, output logic [1:0][2:0] s);
  always_ff @(posedge clk) begin
    q <= {d, d};
    q[-1] <= 1'b0;
    q[8] <= 1'b0;
    s <= {d[2:0], ~d[2:0]};
    s[-1] <= 3'b000;
    s[2] <= 3'b000;
  end
endmodule
