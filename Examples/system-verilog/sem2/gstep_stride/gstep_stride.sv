// SUPPORTED (IEEE 1800-2023 27.4): a stride-2 genvar step is evaluated as a
// constant source-shaped step and drives the even lanes. Xcelium 24.03-s004
// reports x in the undriven output-variable bits, while Icarus 13.0 reports z
// after lowering the partially driven output logic to a net. The named Icarus
// disagreement is bound in harness/sv/cases2.json as
// `iverilog-gstep-stride-undriven-output`.
module gstep_stride #(parameter int N = 4) (
  input  logic [N-1:0] a,
  output logic [N-1:0] y
);
  generate
    for (genvar i = 0; i < N; i += 2) begin : g
      assign y[i] = a[i];
    end
  endgenerate
endmodule
