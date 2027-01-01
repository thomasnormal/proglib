module local_and(input logic a, b, output logic y);
  function automatic logic combine(input logic x, z);
    combine = x;
    combine = combine & z;
  endfunction
  assign y = combine(a, b);
endmodule

module passthrough(input logic d, output logic y);
  assign y = d;
endmodule

module function_scope #(parameter int USE_CHILD = 1)
    (input logic a, b, output logic y, parent_y);
  function automatic logic combine(input logic x, z);
    combine = x;
    combine = combine | z;
  endfunction
  passthrough keep_parent(combine(a, b), parent_y);
  if (USE_CHILD) begin : active
    local_and u(a, b, y);
  end else begin : inactive
    assign y = a;
  end
endmodule
