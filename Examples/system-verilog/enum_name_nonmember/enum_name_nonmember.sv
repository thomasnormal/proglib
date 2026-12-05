/*
:name: enum_name_nonmember
:description: IEEE 1800-2023 Section 6.19.5.6 -- an enum value without a
  declared member has an empty name.
:tags: 6.19.5.6
:type: simulation
*/
module enum_name_nonmember;
  typedef enum {A, B} e_t;
  e_t value;
  initial begin
    value = e_t'(7);
    if (value.name() == "") $display("PASS");
    else $display("FAIL");
    $finish;
  end
endmodule
