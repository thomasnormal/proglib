package packed_struct_array_member_read_e_pkg;
  typedef struct packed {
    logic       v;
    logic [7:0] base;
  } ent_t;
  typedef ent_t [3:0] row_t;
endpackage

module packed_struct_array_member_read_e (
    input packed_struct_array_member_read_e_pkg::row_t tbl,
    input logic [1:0] idx,
    output packed_struct_array_member_read_e_pkg::ent_t o_ent,
    output logic o_v
);
  assign o_ent = tbl[idx];
  assign o_v = tbl[0].v;
endmodule
