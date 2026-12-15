package parameter_expression_pkg;
  localparam int DEPTH = 64;
  localparam int ADDR_W = (DEPTH > 1) ? $clog2(DEPTH) : 1;
endpackage

module parameter_expression_e(
    input logic clk,
    input logic d,
    output logic [parameter_expression_pkg::ADDR_W-1:0] q
);
  always_ff @(posedge clk) begin
    q <= '0;
  end
endmodule
