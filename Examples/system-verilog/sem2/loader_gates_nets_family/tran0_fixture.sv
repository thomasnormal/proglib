module tran0_fixture(input wire a, en, output wire y);
  wire w;
  tranif0 t(w, a, en);
  assign y = w;
endmodule
