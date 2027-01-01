module flat_cell_range #(parameter int P=2)
  (input wire [7:0] a, output wire [1:0] y, z, fixed_d, fixed_a);
  wire [8:1] d [0:0];
  wire [1:8] b [0:0];
  assign d[0] = a;
  assign b[0] = a;
  assign y = d[0][P+1:P];
  assign z = b[0][P:P+1];
  assign fixed_d = d[0][5:4];
  assign fixed_a = b[0][4:5];
endmodule
