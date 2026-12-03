module function_two_calls_runtime_e (
  input logic [3:0] a,
  output logic [3:0] y
);
  function automatic logic [3:0] inc4(input logic [3:0] x);
    return x + 4'd1;
  endfunction
  assign y = inc4(a) ^ inc4(a);
endmodule
