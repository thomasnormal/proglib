module timed_negative_output;
  // PASS is the declared expectation; the model prints a negative result.
  initial begin
    #1;
    $display("FAIL: expected marker");
    $finish;
  end
endmodule
