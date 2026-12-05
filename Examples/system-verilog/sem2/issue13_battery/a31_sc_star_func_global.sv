// Issue 13 schedule battery (r3 audit (clean-room)): always_comb is sensitive to what its functions read, @* only to the arguments (9.2.2.2.2)
module a31_sc_star_func_global(input logic clk, a, d, output logic y1, y2, g);
  function automatic logic f(input logic x);
    return x ^ g;
  endfunction
  always @(posedge clk) g <= d;
  always @* y1 = f(a);
  always_comb y2 = f(a);
endmodule
