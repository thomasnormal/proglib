module enum_wide_tb;
  logic [7:0] a;
  wire [7:0] d5, d8, c5, c8;
  enum_wide_assign #(.W(5)) assign5(a, d5);
  enum_wide_assign #(.W(8)) assign8(a, d8);
  enum_wide_comb #(.W(5)) comb5(a, c5);
  enum_wide_comb #(.W(8)) comb8(a, c8);

  task automatic sample(input logic [7:0] data);
    a = data;
    #1;
    $display("ROW %b %b %b %b %b", a, d5, d8, c5, c8);
  endtask
  initial begin
    sample(8'b00000000);
    sample(8'b00000001);
    sample(8'b10000000);
    sample(8'b01111111);
    sample(8'b11111111);
    sample(8'b10101010);
    sample(8'b0000000x);
    sample(8'bx0000001);
    sample(8'b0000000z);
    sample(8'bz0000001);
    for (int i = 0; i < 8; ++i) begin
      sample(8'b0000000x << i);
      sample(8'b0000000z << i);
    end
    $finish;
  end
endmodule
