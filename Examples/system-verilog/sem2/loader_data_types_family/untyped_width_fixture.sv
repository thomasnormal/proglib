module untyped_width_fixture(output logic [7:0] y);
  localparam P = 8'd5 + 1'b1;
  assign y = P;
endmodule
