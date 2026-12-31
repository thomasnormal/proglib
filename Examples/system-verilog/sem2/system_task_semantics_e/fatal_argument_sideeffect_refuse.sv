module fatal_argument_sideeffect_refuse(
  input logic clk, input logic fire, output logic q, output logic r
);
  function automatic logic emit();
    r = 1'b1;
    emit = 1'b0;
  endfunction
  always_ff @(posedge clk) begin
    q <= 1'b0;
    if (fire) $fatal(1, "%b", emit());
  end
endmodule
