module inactive_child_fixture #(
    parameter int USE_OPTIONAL = 0
) (
    input logic a,
    output logic y
);
  generate
    if (USE_OPTIONAL) begin : optional
      missing_optional_child child(.a(a), .y(y));
    end else begin : portable
      assign y = a;
    end
  endgenerate
endmodule
