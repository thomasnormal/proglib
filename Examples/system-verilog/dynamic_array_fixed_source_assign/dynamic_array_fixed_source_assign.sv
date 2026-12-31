/*
:name: dynamic_array_fixed_source_assign
:description: IEEE 1800-2023 §7.6 whole-array assignment from fixed arrays to dynamic arrays publishes the copied extent.
:tags: 7.6 dynamic array fixed source ascending descending size
:type: simulation
*/
module top;
  int ascending [0:3] = '{8, 9, 10, 11};
  int descending [3:0] = '{12, 13, 14, 15};
  int first[];
  int second[];
  initial begin
    first = ascending;
    second = descending;
    if (first.size() == 4 && second.size() == 4 &&
        first[0] == 8 && first[3] == 11 &&
        second[0] == 12 && second[3] == 15)
      $display("PASS");
    else
      $display("FAIL size=%0d,%0d values=%0d,%0d,%0d,%0d",
               first.size(), second.size(), first[0], first[3],
               second[0], second[3]);
    $finish;
  end
endmodule
