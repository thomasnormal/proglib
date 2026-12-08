module nmos_fixture(input wire a, en, output wire y);
  wire w;
  nmos t(w, a, en);
  assign y = w;
endmodule
