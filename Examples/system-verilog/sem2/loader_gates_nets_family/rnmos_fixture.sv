module rnmos_fixture(input wire a, en, output wire y);
  wire w;
  rnmos t(w, a, en);
  assign y = w;
endmodule
