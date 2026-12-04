/*
:name: empty_dynamic_dimension_queries
:description: IEEE 1800-2023 Section 20.7 -- empty dynamic-array bounds.
:tags: 20.7
:type: simulation
// Expected transcript includes: Q=0 -1 0 -1 0 -1.
*/
module empty_dynamic_dimension_queries;
  int data[];
  initial begin
    $display("Q=%0d %0d %0d %0d %0d %0d",
             $left(data), $right(data), $low(data), $high(data),
             $size(data), $increment(data));
    $finish;
  end
endmodule
