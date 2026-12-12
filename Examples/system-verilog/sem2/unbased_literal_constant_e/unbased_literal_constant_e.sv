package zero_pkg;
  function automatic logic [3:0] zero_value();
    zero_value = '0;
  endfunction
endpackage

module unbased_literal(output logic [3:0] y);
  localparam logic [3:0] VALUE = zero_pkg::zero_value();
  assign y = VALUE;
endmodule
