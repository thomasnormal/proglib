/*
:name: signed_packed_element_array
:description: IEEE 1800-2023 Section 7.4 -- a packed array of signed
  elements is unsigned as an aggregate unless the outer array is signed.
:tags: 7.4
:type: simulation
// Expected transcript includes: RESULT=001100.
*/
module signed_packed_element_array;
  typedef logic signed [1:0] elem_t;
  elem_t [1:0] packed_value;
  logic signed [5:0] result;
  initial begin
    packed_value[1] = -1;
    packed_value[0] = 0;
    result = packed_value;
    $display("RESULT=%b", result);
    $finish;
  end
endmodule
