module constant_function_decl(output logic [7:0] y);
  function automatic int compute(input int x);
    int local_value;
    local_value = x + 1;
    return local_value;
  endfunction
  localparam int VALUE = compute(7);
  assign y = VALUE[7:0];
endmodule
