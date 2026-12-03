// Clean-room W5 fixture: an unsigned operand returned by a signed int function.
package w5_function_return_pkg;
  function automatic int f(input logic [7:0] p);
    return p;
  endfunction
endpackage
module w5_function_return (
  input logic [7:0] a,
  output logic [31:0] y
);
  assign y = w5_function_return_pkg::f(a);
endmodule
