module function_recursive_refuse (
  input logic [3:0] a,
  output logic [3:0] y
);
  function automatic logic [3:0] down(input logic [3:0] x);
    if (x == 0)
      return 0;
    return down(x - 1'b1);
  endfunction
  assign y = down(a);
endmodule
