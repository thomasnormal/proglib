module scalar_multiwriter_refuse(input logic clk_left, input logic clk_right,
  input logic value_left, input logic value_right);
  logic storage;
  always_ff @(posedge clk_left) storage <= value_left;
  always_ff @(posedge clk_right) storage <= value_right;
endmodule
