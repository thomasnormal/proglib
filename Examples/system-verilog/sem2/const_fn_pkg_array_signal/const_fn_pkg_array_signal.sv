// Construct: package localparam array indexed inside a constant function called by a localparam (IEEE 1800-2023 §§11.2.1, 13.4.3).
package const_tbl_pkg;
  typedef struct packed { logic [7:0] val; } entry_t;
  localparam entry_t [1:0] P_TBL = {8'd8, 8'd4};
endpackage

module const_fn_pkg_array_demo (
  input  logic [3:0] i_a,
  output logic [3:0] o_y
);
  function automatic bit all_aligned();
    bit ok;
    ok = 1'b1;
    for (int unsigned i = 0; i < 2; i++) begin
      if ((32'(const_tbl_pkg::P_TBL[i].val) % 32'd4) != 32'd0) ok = 1'b0;
    end
    return ok;
  endfunction
  localparam bit P_OK = all_aligned();
  assign o_y = P_OK ? i_a : 4'h0;
endmodule
