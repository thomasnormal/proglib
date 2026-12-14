module large_function_run_wall(input logic [31:0] i_x, output logic [31:0] o_y);
  function automatic logic [31:0] aggregate(input logic [31:0] x);
    logic [31:0] v0, v1, v2, v3, v4, v5, v6, v7;
    logic [31:0] v8, v9, v10, v11, v12, v13, v14, v15;
    begin
      v0 = x + 32'd0; v1 = v0 + 32'd1; v2 = v1 + 32'd2; v3 = v2 + 32'd3;
      v4 = v3 + 32'd4; v5 = v4 + 32'd5; v6 = v5 + 32'd6; v7 = v6 + 32'd7;
      v8 = v7 + 32'd8; v9 = v8 + 32'd9; v10 = v9 + 32'd10; v11 = v10 + 32'd11;
      v12 = v11 + 32'd12; v13 = v12 + 32'd13; v14 = v13 + 32'd14; v15 = v14 + 32'd15;
      aggregate = v15;
    end
  endfunction
  assign o_y = aggregate(i_x);
endmodule
