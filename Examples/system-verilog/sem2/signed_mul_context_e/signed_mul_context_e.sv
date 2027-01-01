module signed_mul_context_e(
    input logic clk, a, input logic [7:0] w, x,
    output logic signed [16:0] p, output logic q);
  logic cells [0:1];
  assign p = $signed(w) * $signed({1'b0,x});
  always @(posedge clk) begin
    cells[a] <= x[0];
    q <= cells[~a];
  end
endmodule
