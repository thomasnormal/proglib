module notif0_fixture(input wire a, en, output wire y);
  wire w;
  notif0 t(w, a, en);
  assign y = w;
endmodule
