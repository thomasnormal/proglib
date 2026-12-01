// Ascending, non-zero-based descending and non-zero-based ascending packed
// dimensions (IEEE 1800-2023 7.4.2: the right bound of [l:r] is the LSB side).
module pea_ranges (input logic [1:0][2:0] i_a,
                   output logic [0:1][2:0] o_asc,
                   output logic [3:2][2:0] o_nz,
                   output logic [5:6][2:0] o_ascnz);
  assign o_asc[0] = i_a[0];
  assign o_asc[1] = i_a[1];
  assign o_nz[2] = i_a[0];
  assign o_nz[3] = i_a[1];
  assign o_ascnz[5] = i_a[1];
  assign o_ascnz[6] = i_a[0];
endmodule
