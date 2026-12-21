package aggregate_constant_context_e_pkg;
  localparam bit [3:0] MASK = 4'b1010;
endpackage

module aggregate_constant_context_e(output logic [3:0] y);
  function automatic logic [3:0] select_mask(input int i);
    select_mask = aggregate_constant_context_e_pkg::MASK[i] ? 4'hf : 4'h0;
  endfunction
  localparam logic [3:0] VALUE = select_mask(1);
  assign y = VALUE;
endmodule
