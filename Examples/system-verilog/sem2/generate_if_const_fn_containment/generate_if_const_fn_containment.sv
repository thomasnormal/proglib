package generate_if_const_fn_containment_pkg;
  function automatic logic [39:0] wide(input int n);
    return 40'h10_0000_0000 << n;
  endfunction
endpackage

module generate_if_const_fn_containment #(parameter int N = 0)
    (input logic [7:0] a, output logic [7:0] y);
  if (generate_if_const_fn_containment_pkg::wide(N) | 0) begin : selected
    assign y = a ^ 8'hA5;
  end else begin : unselected
    assign y = a ^ 8'h3C;
  end
endmodule
