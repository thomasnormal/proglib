module warning_assertion_action_refuse;
  integer fail_ct;
  initial begin
    assert (1'b0)
      $display("FAIL pass action");
    else begin
      fail_ct++;
      $warning("WARN");
    end
    $display("PASS");
    $finish;
  end
endmodule
