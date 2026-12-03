module function_loop_runtime_e (
  input logic [3:0] a,
  output logic [7:0] y
);
  function automatic logic [7:0] count_bits(input logic [3:0] x);
    logic [7:0] acc;
    acc = 8'd0;
    for (int i = 0; i < 4; i++) begin
      acc = acc + {7'd0, x[i]};
    end
    return acc;
  endfunction
  assign y = count_bits(a);
endmodule
