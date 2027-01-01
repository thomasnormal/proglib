module packed_enum_tb;
  logic [5:0] a;
  wire v2,v3,f2,f3,l2,l3,c2,c3;
  packed_enum_width #(.N(2)) u0(a[3:0],v2);
  packed_enum_width #(.N(3)) u1(a,v3);
  packed_enum_fixed #(.N(2)) u2(a[3:0],f2);
  packed_enum_fixed #(.N(3)) u3(a,f3);
  packed_enum_local #(.N(2)) u4(a[3:0],l2);
  packed_enum_local #(.N(3)) u5(a,l3);
  packed_enum_count #(.N(2)) u6(a[3:0],c2);
  packed_enum_count #(.N(3)) u7(a,c3);
  task automatic row(input logic [5:0] value);
    a=value;
    #1;
    $display("ROW %b %b %b %b %b %b %b %b %b",a,v2,v3,f2,f3,l2,l3,c2,c3);
  endtask
  initial begin
    row(6'b000000);
    row(6'b100000);
    row(6'b010000);
    row(6'b100001);
    row(6'bx00000);
    row(6'b0z0000);
    row(6'b000x00);
    row(6'b00000z);
    $finish;
  end
endmodule
