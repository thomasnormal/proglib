module tran_fixture(input wire a, en, output wire y);
  wire w;
  tranif1 t(w, a, en);
  assign y = w;
endmodule
