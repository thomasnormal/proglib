module tb;
  cast_slice_pkg::req_t i_req;
  logic [5:0] o_y;
  explicit_cast_runtime_demo dut(.i_req(i_req), .o_y(o_y));
  task automatic row(input [8:0] bits);
    begin
      i_req = bits;
      #1;
      $display("ROW req=%b y=%b", bits, o_y);
    end
  endtask
  initial begin
    row(9'b101010101);
    row(9'b111100111);
    row(9'b101010100);
    row(9'b1010x1x0x);
    row(9'bzzzzzzzzz);
    $finish;
  end
endmodule
