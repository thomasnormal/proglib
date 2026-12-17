package cast_pkg;
  localparam logic [15:0] WORDS = {8'd8, 8'd4};
endpackage

module cast_constant(input logic [7:0] i, output logic [7:0] o);
  function automatic bit aligned();
    bit ok;
    ok = 1'b1;
    for (int unsigned k = 0; k < 2; k++) begin
      if ((32'(cast_pkg::WORDS[k*8 +: 8]) % 4) != 0)
        ok = 1'b0;
    end
    return ok;
  endfunction
  localparam int unsigned OFFSET = aligned() ? 8 : 3;
  assign o = i + OFFSET[7:0];
endmodule
