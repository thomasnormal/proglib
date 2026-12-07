module net_delay_fixture(input logic a, output logic y);
  wire #(1, 2) w;
  assign w = a;
  assign y = w;
endmodule
