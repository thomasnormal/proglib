// A continuous assignment calls a package function with a local variable and a loop.
package rcpf_pkg;
  function automatic logic [7:0] ones4(input logic [3:0] x);
    logic [7:0] acc;
    acc = 8'd0;
    for (int unsigned i = 0; i < 4; i++) begin
      acc = acc + {7'd0, x[i]};
    end
    return acc;
  endfunction
endpackage

module rcpf_a (input logic clk, input logic [3:0] d, output logic [7:0] q);
  logic [7:0] y;
  assign y = rcpf_pkg::ones4(d);
  always_ff @(posedge clk) q <= y;
endmodule
