module user_function_call_refuse(input logic [7:0] a, output logic [7:0] y);
  function automatic logic [7:0] twice(input logic [7:0] x);
    twice = x + x;
  endfunction
  assign y = twice(a);
endmodule
