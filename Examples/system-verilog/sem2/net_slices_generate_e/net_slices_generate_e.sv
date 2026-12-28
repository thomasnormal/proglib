// IEEE 1800-2023 §§6.5, 10.3.2: each bit of a net may have its own continuous assignment.
module net_slices_generate_e (input logic [11:0] x, output logic [11:0] y);
  wire [11:0] all;
  for (genvar g = 0; g < 2; g = g + 1) begin : lanes
    assign all[g*6 +: 6] = ~x[g*6 +: 6];
  end
  assign y = all;
endmodule
