// IEEE 1800-2023 §9.4.2: negative-edge event control on a clocked process.
module n1m_negonly (input logic clk, input logic [7:0] d, output logic [15:0] o);
  logic [1:0][7:0] a;
  assign a[0] = d;
  always_ff @(negedge clk) a[1] <= a[0] + 8'd1;
  assign o = a;
endmodule
