package package_cast_p;
  localparam int W = 3;
  function automatic logic [15:0] f(input logic [7:0] x);
    return W'(x);
  endfunction
endpackage
module package_cast (input logic [7:0] a, output logic [15:0] y);
  assign y = package_cast_p::f(a);
endmodule
