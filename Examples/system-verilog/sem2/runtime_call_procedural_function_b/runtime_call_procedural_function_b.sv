// The same function declared in the module itself.
module rcpf_b (input logic [3:0] d, output logic [7:0] y);
  function automatic logic [7:0] ones4(input logic [3:0] x);
    logic [7:0] acc;
    acc = 8'd0;
    for (int i = 0; i < 4; i++) acc = acc + {7'd0, x[i]};
    return acc;
  endfunction
  assign y = ones4(d);
endmodule
