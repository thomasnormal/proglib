module event_multiple_write #(parameter int N = 2) (
  input logic clk,
  input logic [7:0] a [N],
  output logic [7:0] q
);
  logic [7:0] s [N];
  genvar g;
  generate for (g = 0; g < N; g++) begin : gen_s
    always_ff @(posedge clk) s[g] <= a[g];
  end endgenerate
  assign q = s[0];
endmodule
