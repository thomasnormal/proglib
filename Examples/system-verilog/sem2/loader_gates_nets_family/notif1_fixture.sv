module notif1_fixture(input wire a, en, output wire y);
  wire w;
  notif1 t(w, a, en);
  assign y = w;
endmodule
