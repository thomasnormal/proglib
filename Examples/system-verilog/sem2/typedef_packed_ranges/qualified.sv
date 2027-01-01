package word_pkg;
  typedef logic [1:0] elem_t;
endpackage
module qualified #(parameter int unsigned N = 2) (
  input logic [2*N:0] a, output logic y
);
  typedef struct packed { word_pkg::elem_t [N-1:0] lane; logic valid; } record_t;
  record_t data;
  assign data = a;
  assign y = ^data;
endmodule
