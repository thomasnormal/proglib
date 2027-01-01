module controls(input logic clk, a, input logic [7:0] w, x,
                output logic [16:0] u, m, c, output logic [8:0] n, output logic q);
  logic cells [0:1];
  assign u = w * {1'b0,x};
  assign m = $signed(w) * {1'b0,x};
  assign n = $signed(w) * $signed({1'b0,x});
  assign c = $signed($signed(w) * $signed({1'b0,x}));
  always @(posedge clk) begin
    cells[a] <= x[0];
    q <= cells[~a];
  end
endmodule
