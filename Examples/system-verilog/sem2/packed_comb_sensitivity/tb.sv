module tb;
  logic [2:0] a;
  wire [0:0] y0_1;
  explicit_comb #(1) c0_1(a[0:0],y0_1);
  wire [1:0] y0_2;
  explicit_comb #(2) c0_2(a[1:0],y0_2);
  wire [2:0] y0_3;
  explicit_comb #(3) c0_3(a[2:0],y0_3);
  wire [0:0] y1_1;
  packed_swap #(1) c1_1(a[0:0],y1_1);
  wire [1:0] y1_2;
  packed_swap #(2) c1_2(a[1:0],y1_2);
  wire [2:0] y1_3;
  packed_swap #(3) c1_3(a[2:0],y1_3);
  wire [0:0] y2_1;
  packed_block #(1) c2_1(a[0:0],y2_1);
  wire [1:0] y2_2;
  packed_block #(2) c2_2(a[1:0],y2_2);
  wire [2:0] y2_3;
  packed_block #(3) c2_3(a[2:0],y2_3);
  wire [0:0] y3_1;
  packed_direct #(1) c3_1(a[0:0],y3_1);
  wire [1:0] y3_2;
  packed_direct #(2) c3_2(a[1:0],y3_2);
  wire [2:0] y3_3;
  packed_direct #(3) c3_3(a[2:0],y3_3);
  wire [0:0] y4_1;
  packed_cont #(1) c4_1(a[0:0],y4_1);
  wire [1:0] y4_2;
  packed_cont #(2) c4_2(a[1:0],y4_2);
  wire [2:0] y4_3;
  packed_cont #(3) c4_3(a[2:0],y4_3);
  wire [0:0] y5_1;
  packed_whole #(1) c5_1(a[0:0],y5_1);
  wire [1:0] y5_2;
  packed_whole #(2) c5_2(a[1:0],y5_2);
  wire [2:0] y5_3;
  packed_whole #(3) c5_3(a[2:0],y5_3);
  wire [0:0] y6_1;
  packed_range #(1) c6_1(a[0:0],y6_1);
  wire [1:0] y6_2;
  packed_range #(2) c6_2(a[1:0],y6_2);
  wire [2:0] y6_3;
  packed_range #(3) c6_3(a[2:0],y6_3);
  function automatic logic sym(input integer digit);
    case(digit)
      0: sym = 1'b0;
      1: sym = 1'b1;
      2: sym = 1'bx;
      3: sym = 1'bz;
    endcase
  endfunction
  initial begin
    for (integer i=0; i<64; i++) begin
      a = {sym(i/16),sym(i/4%4),sym(i%4)};
      #1 $display("ROW %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b %b",a,y0_1,y0_2,y0_3,y1_1,y1_2,y1_3,y2_1,y2_2,y2_3,y3_1,y3_2,y3_3,y4_1,y4_2,y4_3,y5_1,y5_2,y5_3,y6_1,y6_2,y6_3);
    end
  end
endmodule
