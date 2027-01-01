module m0_wired_output(input wire [3:0] a,
                       output wand [3:0] wa, output wor [3:0] wo,
                       output triand [3:0] ta, output trior [3:0] to_bus);
  assign wa = a;
  assign wo = a;
  assign ta = a;
  assign to_bus = a;
endmodule
