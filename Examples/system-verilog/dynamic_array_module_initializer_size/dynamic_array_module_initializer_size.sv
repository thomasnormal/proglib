/* IEEE 1800-2023 §§7.5.1 and 7.11: a module-scope dynamic-array
 * declaration initializer is live before the first procedural statement. */
module top;
  int values[] = new[7];
  int result;
  initial begin
    result = $size(values);
    if (result === 7)
      $display("PASS");
    else
      $display("FAIL size=%0d", result);
    $finish;
  end
endmodule
