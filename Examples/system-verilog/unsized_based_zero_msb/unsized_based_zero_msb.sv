/*
:name: unsized_based_zero_msb
:description: IEEE 1800-2023 Section 5.7.1 -- an interior x digit in an
  unsized hexadecimal literal does not fill the more-significant context.
:tags: 5.7.1
:type: simulation
*/
module unsized_based_zero_msb;
  logic [39:0] value;
  initial begin
    value = 'h0x0000000;
    $display("%b", value[39:32]);
    $finish;
  end
endmodule
