// Parameter-dependent width expression in a constant sized cast.
// IEEE 1800-2023 §§6.24.1 and 11.2.1.
module param_dep_width_cond_const #(
  parameter int unsigned D = 2
) (
  input logic [D-1:0] i_data,
  output logic [D-1:0] o_data
);
  localparam int unsigned PW = (D > 1) ? $clog2(D) : 1;
  localparam logic [PW-1:0] LAST = PW'(D - 1);
  assign o_data = (LAST == '0) ? '0 : i_data;
endmodule
