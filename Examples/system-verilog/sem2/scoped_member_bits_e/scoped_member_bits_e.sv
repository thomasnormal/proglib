package p_types;
  typedef struct packed { logic [7:0] sequence_f; logic [3:0] epoch; } header_t;
endpackage
package p_consts;
  localparam p_types::header_t header_zero = '0;
  localparam int W = $bits(header_zero.sequence_f);
endpackage
module m(input logic [p_consts::W-1:0] a, output logic [p_consts::W-1:0] b);
  assign b = a;
endmodule
