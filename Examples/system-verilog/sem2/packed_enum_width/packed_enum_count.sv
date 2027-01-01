package element_pkg;
  localparam int N=2;
  typedef enum logic [N-1:0] {ZERO=0, ONE=1} code_t;
endpackage
module packed_enum_count #(parameter int unsigned N=2)
  (input logic [2*N-1:0] a, output logic y);
  always_comb begin
    element_pkg::code_t [N-1:0] pair;
    pair=a;
    y=^pair;
  end
endmodule
