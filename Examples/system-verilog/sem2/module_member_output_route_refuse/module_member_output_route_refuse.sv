typedef struct packed {
  logic [3:0] data;
} packed_out_t;

module module_member_output_route_child(
  input logic [3:0] i,
  output logic [3:0] o
);
  assign o = i;
endmodule

module module_member_output_route_refuse(
  input logic [3:0] i,
  output packed_out_t o
);
  module_member_output_route_child u(.i(i), .o(o.data));
endmodule
