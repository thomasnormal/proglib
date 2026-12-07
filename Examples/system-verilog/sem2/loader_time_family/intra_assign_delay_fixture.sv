module intra_assign_delay_fixture(input logic clk, input logic a, output logic y);
  always_ff @(posedge clk)
    y <= #1 a;
endmodule
