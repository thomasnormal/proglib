package base_pkg;
  parameter int ROWS = 8;
endpackage

package geom_pkg;
  localparam int ROWS = base_pkg::ROWS;
  function automatic bit legal(input int r);
    localparam int SHIFT = $clog2(ROWS);
    legal = (r >= 1) && (r <= ROWS) && ((1 << SHIFT) >= ROWS);
  endfunction
endpackage

module generate_chain_e(input logic a, output logic y);
  if (geom_pkg::legal(4)) begin : good
    assign y = a;
  end else begin : bad
    assign y = 1'b0;
  end
endmodule
