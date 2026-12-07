module cmos_fixture(input wire a, n, p, output wire y);
  wire w;
  cmos t(w, a, n, p);
  assign y = w;
endmodule
