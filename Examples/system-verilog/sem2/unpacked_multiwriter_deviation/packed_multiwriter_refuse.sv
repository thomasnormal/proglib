module packed_multiwriter_refuse(input logic clk_left, input logic clk_right,
  input logic [2:0] index_left, input logic [2:0] index_right,
  input logic value_left, input logic value_right);
  logic [7:0] storage;
  always_ff @(posedge clk_left) storage[index_left] <= value_left;
  always_ff @(posedge clk_right) storage[index_right] <= value_right;
endmodule
