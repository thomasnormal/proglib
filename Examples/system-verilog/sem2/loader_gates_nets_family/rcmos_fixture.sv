module rcmos_fixture(input wire a, n, p, output wire y);
  wire w;
  rcmos t(w, a, n, p);
  assign y = w;
endmodule
