module warning_body_refuse;
  initial begin
    $warning("WARN");
    $display("PASS");
    $finish;
  end
endmodule
