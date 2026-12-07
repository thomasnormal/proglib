module rtran_fixture(input wire a, en, output wire y);
  wire w;
  rtranif1 t(w, a, en);
  assign y = w;
endmodule
