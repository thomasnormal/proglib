module wrapped #(parameter int LG=2) (input logic clk, input logic [LG-1:0] data, output logic last);
  inner #(.LG(LG)) u (.clk(clk), .data(data), .last(last));
endmodule
module inner #(parameter int LG=2) (input logic clk, input logic [LG-1:0] data, output logic last);
  localparam int LEN = 1 << LG;
  always_ff @(posedge clk) last <= data == LG'(LEN - 2);
endmodule
