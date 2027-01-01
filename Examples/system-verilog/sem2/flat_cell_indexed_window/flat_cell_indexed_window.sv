// IEEE 1800-2023 §§7.4 and 11.5.1. Packed labels follow the cell's range.
module flat_cell_indexed_window #(parameter int P = 1)
    (input wire [7:0] a, output wire [1:0] y, z, p);
  wire [7:0] m [0:0];
  wire [0:7] n [1:1];
  assign m[0] = a;
  assign n[1] = a;
  assign y = m[0][1 +: 2];
  assign z = n[1][3 -: 2];
  assign p = m[0][P +: 2];
endmodule
