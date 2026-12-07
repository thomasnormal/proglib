module bufif0_fixture(input wire a, en, output wire y);
  wire w;
  bufif0 t(w, a, en);
  assign y = w;
endmodule
