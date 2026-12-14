module parameter_dependent_sized_constant_e #(
  parameter int unsigned D = 2
) (
  input logic [D-1:0] i_data,
  output logic [D-1:0] o_data
);
  localparam int unsigned PW = (D > 1) ? $clog2(D) : 1;
  localparam logic [PW-1:0] LAST = PW'(D - 1);
  assign o_data = (LAST == '0) ? '0 : i_data;
endmodule
