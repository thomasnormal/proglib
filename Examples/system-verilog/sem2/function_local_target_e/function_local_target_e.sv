module function_local_target_e(output logic y);
  function automatic logic f(input logic x);
    logic local_bit;
    local_bit = x;
    local_bit = ~local_bit;
    f = local_bit;
  endfunction
  initial y = f(1'b0);
endmodule
