module q36_param_target_sig #(parameter int W = 16) (input logic [15:0] a16, input logic [15:0] b16, output logic [63:0] y);
  logic [W-1:0] yw;
  assign yw = a16;
  assign y = {{(64-W){1'b0}}, yw};
endmodule
