module time_zero_ordering_e(
    input logic clk,
    input logic d,
    output logic comb_value,
    output logic registered_value
);
  always_comb begin
    comb_value = clk ? d : 1'b0;
  end
  always_ff @(posedge clk) begin
    registered_value <= comb_value;
  end
endmodule
