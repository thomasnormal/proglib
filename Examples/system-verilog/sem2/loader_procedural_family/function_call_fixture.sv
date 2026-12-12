module function_call_fixture(input logic src, output logic dst);
  logic state;
  function automatic logic helper(input logic value);
    state = value;
    return value;
  endfunction
  always_comb begin
    helper(src);
    dst = state;
  end
endmodule
