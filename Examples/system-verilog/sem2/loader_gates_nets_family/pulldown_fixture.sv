module pulldown_fixture(output wire y);
  wire w;
  pulldown t(w);
  assign y = w;
endmodule
