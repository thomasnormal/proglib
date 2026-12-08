module pmos_fixture(input wire a, en, output wire y);
  wire w;
  pmos t(w, a, en);
  assign y = w;
endmodule
