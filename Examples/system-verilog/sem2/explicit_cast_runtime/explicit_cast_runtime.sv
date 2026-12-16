// Construct: explicit width cast on a packed struct member part-select W'(s.fld[hi:lo]) in runtime assign (IEEE 1800-2023 §§6.24.1, 7.2.1).
package cast_slice_pkg;
  typedef struct packed {
    logic [7:0] off;
    logic       en;
  } req_t;
endpackage

module explicit_cast_runtime_demo (
  input  cast_slice_pkg::req_t i_req,
  output logic [5:0]           o_y
);
  localparam int unsigned AW = 4;
  localparam int unsigned RW = 6;
  assign o_y = i_req.en ? RW'(i_req.off[AW-1:0]) : {RW{i_req.off[7] ^ i_req.off[6] ^ i_req.off[5] ^ i_req.off[4]}};
endmodule
