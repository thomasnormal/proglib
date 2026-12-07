module bufif1_fixture(input wire a, en, output wire y);
  wire w;
  bufif1 t(w, a, en);
  assign y = w;
endmodule
