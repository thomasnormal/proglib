package word_pkg_e;
  localparam logic [15:0] WORDS = {8'd8, 8'd4};
endpackage

module explicit_conversion_e(input logic [7:0] a, output logic [7:0] y);
  function automatic bit aligned();
    aligned = (32'(word_pkg_e::WORDS[7:0]) % 4) == 0;
  endfunction
  localparam int OFFSET = aligned() ? 8 : 3;
  assign y = a + OFFSET[7:0];
endmodule
