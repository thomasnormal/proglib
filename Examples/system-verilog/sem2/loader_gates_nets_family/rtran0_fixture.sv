module rtran0_fixture(input wire a, en, output wire y);
  wire w;
  rtranif0 t(w, a, en);
  assign y = w;
endmodule
