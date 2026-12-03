module severity_argument_sideeffect_refuse(
  input logic clk, input logic fire, output logic q, output logic r
);
  function automatic logic emit();
    r = 1'b1;
    emit = 1'b0;
  endfunction
  always_ff @(posedge clk) begin
    q <= 1'b0;
    if (fire) $error("%b", emit());
  end
endmodule
