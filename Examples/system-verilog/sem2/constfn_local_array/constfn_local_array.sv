package constfn_local_array_pkg;
  localparam int unsigned P_N = 2;
  localparam bit [7:0] P_ROM [P_N] = '{8'h11, 8'h00};
  function automatic bit first_nonzero(input bit [7:0] src [P_N]);
    bit [7:0] local_rom [P_N];
    local_rom[0] = src[0];
    local_rom[1] = src[1];
    return (local_rom[0] != 0);
  endfunction
  localparam bit P_OK = first_nonzero(P_ROM);
endpackage
module constfn_local_array #(parameter bit P = constfn_local_array_pkg::P_OK)(output logic y);
  assign y = P;
endmodule
