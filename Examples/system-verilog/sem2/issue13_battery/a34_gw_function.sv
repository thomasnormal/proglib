// Issue 13 schedule battery (r3 audit (clean-room)): clock read through a function argument
module a34_gw_function(input logic clk, a, output logic y, q);
  function automatic logic pass(input logic x);
    return x;
  endfunction
  always_comb y = pass(clk) ^ a;
  always_ff @(posedge clk) q <= y;
endmodule
