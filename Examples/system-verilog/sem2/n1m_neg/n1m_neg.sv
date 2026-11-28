// IEEE 1800-2023 §9.4.2: a negative-edge process beside a positive-edge process.
module n1m_neg (input logic clk, input logic [7:0] d, output logic [23:0] o);
  logic [2:0][7:0] a;
  assign a[0] = d;
  always_ff @(posedge clk) a[1] <= a[0] + 8'd1;
  always_ff @(negedge clk) a[2] <= a[1];
  assign o = a;
endmodule
