module enum_tb;
  logic [2:0] a;
  wire [2:0] c2, c3, f2, f3;
  wire m2, m3, e2, e3;
  enum_cast #(.N(2)) cast2(a, c2);
  enum_cast #(.N(3)) cast3(a, c3);
  enum_member #(.N(2)) member2(a[1:0], m2);
  enum_member #(.N(3)) member3(a, m3);
  enum_fixed #(.N(2)) fixed2(a, f2, e2);
  enum_fixed #(.N(3)) fixed3(a, f3, e3);

  wire [2:0] tq2, tq3, vq2, vq3, tb2, tb3, vb2, vb3;
  wire [2:0] y2, z2, t2, v2, y3, z3, t3, v3;
  enum_type_query #(.N(2)) type_query2(a, tq2);
  enum_type_query #(.N(3)) type_query3(a, tq3);
  enum_var_query #(.N(2)) var_query2(a, vq2);
  enum_var_query #(.N(3)) var_query3(a, vq3);
  enum_type_bound #(.N(2)) type_bound2(a, tb2);
  enum_type_bound #(.N(3)) type_bound3(a, tb3);
  enum_var_bound #(.N(2)) var_bound2(a, vb2);
  enum_var_bound #(.N(3)) var_bound3(a, vb3);
  enum_query_fixed #(.N(2)) query_fixed2(a, y2, z2, t2, v2);
  enum_query_fixed #(.N(3)) query_fixed3(a, y3, z3, t3, v3);

  wire [2:0] p2, p3, u2, u3, fp2, fu2, fp3, fu3;
  wire [3:0] s2, s3, fs2, fs3;
  enum_packed_alias #(.N(2)) packed2(a, p2);
  enum_packed_alias #(.N(3)) packed3(a, p3);
  enum_unpacked_alias #(.N(2)) unpacked2(a, u2);
  enum_unpacked_alias #(.N(3)) unpacked3(a, u3);
  enum_struct_bound #(.N(2)) struct2(a, s2);
  enum_struct_bound #(.N(3)) struct3(a, s3);
  enum_nested_fixed #(.N(2)) nested2(a, fp2, fu2, fs2);
  enum_nested_fixed #(.N(3)) nested3(a, fp3, fu3, fs3);

  task automatic sample(input logic [2:0] data);
    a = data;
    #1;
    $display("ROW %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b",
             a, c2, c3, m2, m3, f2, e2, f3, e3, tq2, tq3, vq2, vq3, tb2, tb3, vb2, vb3,
             y2, z2, t2, v2, y3, z3, t3, v3,
             p2, p3, u2, u3, s2, s3, fp2, fu2, fs2, fp3, fu3, fs3);
  endtask
  initial begin
    sample(3'b000);
    sample(3'b001);
    sample(3'b101);
    sample(3'b111);
    sample(3'bx01);
    sample(3'bz01);
    sample(3'b0x1);
    sample(3'b0z1);
    sample(3'b00x);
    sample(3'b00z);
    $finish;
  end
endmodule
