module partial_wire_fixture(
  input logic a,
  output wire [1:0] y
);
  assign y[0] = a;
endmodule
