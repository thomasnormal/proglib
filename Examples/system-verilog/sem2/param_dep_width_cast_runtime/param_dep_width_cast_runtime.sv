// Construct: parameter-width explicit size cast W'(expr) in a runtime continuous assignment (IEEE 1800-2023 §6.24.1).
module param_dep_width_cast_runtime #(
  parameter int unsigned N = 8,
  parameter int unsigned K = 4
) (
  input  logic [$clog2(N)-1:0] i_idx,
  input  logic [$clog2(K)-1:0] i_off,
  output logic [$clog2(N*K)-1:0] o_addr
);
  localparam int unsigned AW = $clog2(N * K);
  localparam int unsigned IW = $clog2(N);
  logic [AW-1:0] addr_w;
  assign addr_w = (AW'(i_idx[IW-1:0]) * AW'(K)) + AW'(i_off);
  assign o_addr = addr_w;
endmodule
