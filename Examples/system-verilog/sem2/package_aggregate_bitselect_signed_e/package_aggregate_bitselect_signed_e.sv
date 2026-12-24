package package_aggregate_bitselect_signed_e_pkg;
  localparam logic signed [3:0] MASK = 4'b1010;
endpackage

module package_aggregate_bitselect_signed_e(output logic [3:0] y);
  localparam logic [3:0] VALUE =
    package_aggregate_bitselect_signed_e_pkg::MASK[1] + 4'b0000;
  assign y = VALUE;
endmodule
