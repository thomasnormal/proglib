module tb;
  wire add4_hit, sub3_hit, mul2_hit, param_hit, signed_hit, unsigned_hit;
  generate_step_constant_e dut(.*);
  initial begin
    #1 $display("ROW %b %b %b %b %b %b", add4_hit, sub3_hit, mul2_hit,
                param_hit, signed_hit, unsigned_hit);
    $finish;
  end
endmodule
