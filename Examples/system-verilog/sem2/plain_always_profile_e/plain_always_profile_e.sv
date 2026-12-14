// Clean-room fixture: source-level event-controlled always process.
module plain_always_profile_e(
    input logic clk,
    input logic d,
    output logic q
);
  always @(posedge clk)
    q <= d;
endmodule
