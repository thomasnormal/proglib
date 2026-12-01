module unsigned_bound_e #(parameter int unsigned P = 3) (output logic [P:0] y);
  localparam int unsigned LP = P;
  logic [LP:0] z;
  assign y = '0;
  assign z = '0;
endmodule
