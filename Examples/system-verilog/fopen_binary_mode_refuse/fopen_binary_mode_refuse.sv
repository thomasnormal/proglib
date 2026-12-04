/*
:name: fopen_binary_mode_refuse
:description: IEEE 1800-2023 Section 21.3.1 binary file modes are valid,
  but file-descriptor semantics are outside the self-check tier.
:tags: 21.3.1
:type: simulation
*/
module fopen_binary_mode_refuse;
  integer fd;
  initial begin
    fd = $fopen("neutral.bin", "wb");
    if (fd == 0) $display("OPEN FAILED");
    else $display("OPENED");
    $finish;
  end
endmodule
