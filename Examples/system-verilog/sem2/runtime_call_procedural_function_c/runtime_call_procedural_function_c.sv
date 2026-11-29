// A package function with one local variable (no loop), called at run time.
package rcpf_pkg_c;
  function automatic logic [7:0] add1(input logic [7:0] x);
    logic [7:0] t;
    t = x + 8'd1;
    return t;
  endfunction
endpackage

module rcpf_c (input logic clk, input logic [7:0] d, output logic [7:0] q);
  logic [7:0] y;
  assign y = rcpf_pkg_c::add1(d);
  always_ff @(posedge clk) q <= y;
endmodule
