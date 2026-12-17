// Construct: parent passing parameter override to child whose localparam uses parameter-width explicit cast (IEEE 1800-2023 §§6.24.1, 23.3).
module p3_fifo #(
  parameter int unsigned DEPTH = 4,
  parameter int unsigned WIDTH = 8
) (
  input  logic [WIDTH-1:0] i_d,
  output logic [WIDTH-1:0] o_q
);
  localparam int unsigned PW = $clog2(DEPTH);
  localparam logic [PW-1:0] P_LAST = PW'(DEPTH - 1);
  assign o_q = i_d ^ {{(WIDTH-PW){1'b0}}, P_LAST};
endmodule

module p3_parent (
  input  logic [7:0] i_d,
  output logic [7:0] o_q
);
  p3_fifo #(.DEPTH(8), .WIDTH(8)) u_fifo (.i_d(i_d), .o_q(o_q));
endmodule
