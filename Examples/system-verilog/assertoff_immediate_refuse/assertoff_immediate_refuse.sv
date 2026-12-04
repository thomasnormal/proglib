/*
:name: assertoff_immediate_refuse
:description: IEEE 1800-2023 assertion-control tasks affect immediate
  assertion reporting state, which the self-check tier does not model.
:tags: 16.15
:type: simulation
*/
module assertoff_immediate_refuse;
  integer count = 0;
  initial begin
    $assertoff;
    assert (0) else count = count + 1;
    $display("COUNT=%0d", count);
    $finish;
  end
endmodule
