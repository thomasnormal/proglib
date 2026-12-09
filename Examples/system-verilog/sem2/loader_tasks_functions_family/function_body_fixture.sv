module function_body_fixture(input logic [3:0] a, output logic [3:0] y);
  function automatic logic [3:0] step(input logic [3:0] x);
    integer i;
    step = 4'd0;
    for (i = 0; i < 4; i = i + 1) begin
      step = step + x;
    end
  endfunction
  assign y = step(a);
endmodule
