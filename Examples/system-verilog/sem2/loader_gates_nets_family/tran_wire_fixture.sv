module tran_wire_fixture(input wire a, output wire y);
  wire w;
  tran t(w, a);
  assign y = w;
endmodule
