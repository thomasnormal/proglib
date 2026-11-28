// IEEE 1800-2023 §9.4.2: the negedge update is sampled before the following posedge NBA.
module n1m_neg_pmix (input logic clk, input logic [7:0] d, output logic [15:0] o);
  logic [7:0] q;
  always_ff @(negedge clk) q <= d;
  always_ff @(posedge clk) o <= {q, d};
endmodule
