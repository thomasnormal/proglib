module tb;
  logic [31:0] q0,q1,q2,q3,q4,q5,q6,q7;
  loop_bound_containment #(.MODE(0)) d0(q0);
  loop_bound_containment #(.MODE(1)) d1(q1);
  loop_bound_containment #(.MODE(2)) d2(q2);
  loop_bound_containment #(.MODE(3)) d3(q3);
  loop_bound_containment #(.MODE(4), .P(8'd200)) d4(q4);
  loop_bound_containment #(.MODE(5)) d5(q5);
  loop_bound_containment #(.MODE(6)) d6(q6);
  loop_bound_containment #(.MODE(7)) d7(q7);
  initial begin #1;
    $display("ROW mode=0 q=%0d", q0); $display("ROW mode=1 q=%0d", q1);
    $display("ROW mode=2 q=%0d", q2); $display("ROW mode=3 q=%0d", q3);
    $display("ROW mode=4 q=%0d", q4); $display("ROW mode=5 q=%0d", q5);
    $display("ROW mode=6 q=%0d", q6); $display("ROW mode=7 q=%0d", q7); $finish;
  end
endmodule
