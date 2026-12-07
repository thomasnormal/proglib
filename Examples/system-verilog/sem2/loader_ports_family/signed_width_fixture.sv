module signed_width_child(input logic signed [3:0] a, output logic y);
  assign y = a[3];
endmodule

module signed_width_fixture(input logic [1:0] a, output logic y);
  signed_width_child child(.a(a), .y(y));
endmodule
