module packed_array_struct_recursive;
  typedef struct packed {
    bit [3:0] hi;
    bit [3:0] lo;
  } pair_t;

  pair_t [3:0] cells;

  initial begin
    cells[0].hi = 4'ha;
    cells[0].lo = 4'hb;
    cells[3].hi = 4'hc;
    cells[3].lo = 4'hd;
    if (cells[0] === 8'hab && cells[3] === 8'hcd)
      $display("PASS");
    else
      $display("FAIL");
    $finish;
  end
endmodule
