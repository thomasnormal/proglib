module comb_clocked_localparam_e #(parameter int W = 4) (
  input logic clk,
  input logic [W-1:0] a,
  output logic [W-1:0] y
);
  localparam logic [1:0] MODE = 2'b01;
  logic [W-1:0] t;
  always_comb begin
    t = '0;
    if (MODE[0]) t = a;
  end
  always_ff @(posedge clk) y <= t;
endmodule
