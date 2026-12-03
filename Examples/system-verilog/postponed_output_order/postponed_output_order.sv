module postponed_output_order;
  integer value;

  initial begin
    value = 1;
    $strobe("STROBE %0d", value);
  end

  initial begin
    $monitor("MONITOR %0d", value);
  end
endmodule
