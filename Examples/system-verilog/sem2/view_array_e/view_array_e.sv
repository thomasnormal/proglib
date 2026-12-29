// A fixed unpacked net view built by nested generate loops.
module view_array_leaf_e(input logic [7:0] d, input logic [1:0] i,
    output logic [3:0] y);
  wire [3:0] view [0:1];
  genvar r;
  generate
    for (r = 0; r < 2; r = r + 1) begin : rows
      assign view[r] = d[r*4 +: 4];
    end
  endgenerate
  assign y = view[i];
endmodule

module view_array_e(input logic clk, input logic [7:0] d, input logic [1:0] i,
    output logic [3:0] y, output logic [3:0] child_y,
    output logic [3:0] static0, output logic [3:0] static1);
  logic [7:0] flat;
  wire [3:0] view [0:1];
  genvar r, c;
  generate
    for (r = 0; r < 2; r = r + 1) begin : rows
      for (c = 0; c < 1; c = c + 1) begin : cols
        assign view[r] = flat[r*4 +: 4];
      end
    end
  endgenerate
  always_ff @(posedge clk) flat <= d;
  assign y = view[i];
  assign static0 = view[0];
  assign static1 = view[1];
  view_array_leaf_e child(.d(d), .i(i), .y(child_y));
endmodule
