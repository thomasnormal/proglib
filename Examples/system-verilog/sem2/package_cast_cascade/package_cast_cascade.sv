// Construct: package localparam cast cascade through $clog2 (IEEE 1800-2023 §§6.24.1, 11.2.1, 13.4.3).
package package_cast_cascade_pkg;
  localparam int unsigned P_SZ = 16;
  localparam int unsigned P_SH = unsigned'($clog2(P_SZ));
  localparam int unsigned P_SH_PLUS = P_SH + 1;
endpackage

module package_cast_cascade (
  input logic [4:0] i_a,
  output logic [4:0] o_y
);
  assign o_y = i_a ^ package_cast_cascade_pkg::P_SH_PLUS[4:0];
endmodule
