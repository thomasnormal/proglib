module rpmos_fixture(input wire a, p, output wire y);
  wire w;
  rpmos t(w, a, p);
  assign y = w;
endmodule
