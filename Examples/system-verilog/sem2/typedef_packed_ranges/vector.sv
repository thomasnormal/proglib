package vec_pkg;
  typedef logic [1:0] elem_t;
  localparam int N = 2;
endpackage
module vector #(parameter int unsigned N = 2) (
  input logic [2*N-1:0] a, output logic y
);
  vec_pkg::elem_t [N-1:0] data;
  assign data = a;
  assign y = ^data;
endmodule
