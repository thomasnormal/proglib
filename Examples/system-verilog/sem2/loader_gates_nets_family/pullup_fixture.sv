module pullup_fixture(output wire y);
  wire w;
  pullup t(w);
  assign y = w;
endmodule
