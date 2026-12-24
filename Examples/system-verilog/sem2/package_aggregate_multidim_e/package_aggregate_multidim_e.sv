package package_aggregate_multidim_e_pkg;
  localparam logic [1:0][3:0] ARR = 8'b10100101;
endpackage

module package_aggregate_multidim_e(output logic [11:0] y);
  function automatic logic [3:0] select_arr(input int i);
    select_arr = package_aggregate_multidim_e_pkg::ARR[i];
  endfunction
  localparam logic [3:0] A0 = select_arr(0);
  localparam logic [3:0] A1 = select_arr(1);
  assign y = {A0, A1, package_aggregate_multidim_e_pkg::ARR[0]};
endmodule
