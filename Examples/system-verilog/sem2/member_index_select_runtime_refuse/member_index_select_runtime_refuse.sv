// Computed genvar bit select through a packed struct member (IEEE 1800-2023 §§7.2.1, 11.5.1).
package member_sel_pkg;
  typedef struct packed {
    logic [3:0] bits;
    logic       en;
  } item_t;
endpackage

module member_index_select_runtime_refuse (
  input  member_sel_pkg::item_t i_item,
  output logic [7:0]             o_y
);
  for (genvar k = 0; k < 8; k++) begin : g_bit
    assign o_y[k] = i_item.en ? i_item.bits[k / 2] : 1'b0;
  end
endmodule
