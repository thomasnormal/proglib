module parser_failure_refuse(input logic clk, output logic q);
  logic d;
  always_ff @(posedge clk) begin
    q <= missing_signal;
  end
endmodule
