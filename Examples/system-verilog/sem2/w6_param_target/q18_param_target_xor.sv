package q18_param_target_xor_p;
function automatic logic [15:0] xor16(input logic [15:0] p, input logic [15:0] q);
  return p ^ q;
endfunction
function automatic logic [15:0] add16w(input logic [15:0] p, input logic [15:0] q);
  return p + q;
endfunction
function automatic logic [15:0] avg16(input logic [15:0] p, input logic [15:0] q);
  return (p + q) >> 1;
endfunction
function automatic logic signed [15:0] sxor16(input logic signed [15:0] p, input logic signed [15:0] q);
  return p ^ q;
endfunction
function automatic logic [3:0] xor4(input logic [3:0] p, input logic [3:0] q);
  return p ^ q;
endfunction
function automatic logic [15:0] h8to16(input logic signed [7:0] p);
  return p >> 1;
endfunction
function automatic logic signed [15:0] sdiv8(input logic signed [7:0] p, input logic signed [7:0] q);
  return p / q;
endfunction
function automatic logic signed [15:0] spow8(input logic signed [7:0] p);
  return p ** 3;
endfunction
function automatic logic [15:0] shl8(input logic [7:0] p, input logic [7:0] q);
  return p << q;
endfunction
function automatic logic [15:0] scmp8(input logic signed [7:0] p, input logic signed [7:0] q);
  return p < q;
endfunction
function automatic logic signed [15:0] sashr8(input logic signed [7:0] p, input logic [7:0] q);
  return p >>> q;
endfunction
endpackage
module q18_param_target_xor #(parameter int W = 16) (input logic [15:0] a16, input logic [15:0] b16, output logic [63:0] y);
  logic [W-1:0] yw;
  assign yw = q18_param_target_xor_p::xor16(a16, b16);
  assign y = {{(64-W){1'b0}}, yw};
endmodule
