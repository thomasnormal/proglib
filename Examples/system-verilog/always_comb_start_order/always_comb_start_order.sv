module always_comb_start_order;
  int source, result, runs;
  always_comb begin
    runs = runs + 1;
    result = source;
  end
  initial begin
    source = 1;
    $display("runs=%0d result=%0d", runs, result);
  end
endmodule
