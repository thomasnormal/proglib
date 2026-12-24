module runtime_unpacked_range_labels_e(
  input logic [7:0] v,
  input logic signed [2:0] si,
  input logic [2:0] ui,
  output logic [7:0] n_s, n_u, d_s, d_u, z_s, z_u, a_s, a_u, p_s, p_u
);
  logic [7:0] n_sx [-2:1]; logic [7:0] n_ux [-2:1];
  logic [7:0] d_sx [1:-2]; logic [7:0] d_ux [1:-2];
  logic [7:0] z_sx [3:0]; logic [7:0] z_ux [3:0];
  logic [7:0] a_sx [0:3]; logic [7:0] a_ux [0:3];
  logic [7:0] p_sx [2:5]; logic [7:0] p_ux [2:5];
  always_comb begin
    n_sx[-2]=8'h12; n_sx[-1]=8'h23; n_sx[0]=8'h34; n_sx[1]=8'h45;
    n_ux[-2]=8'h12; n_ux[-1]=8'h23; n_ux[0]=8'h34; n_ux[1]=8'h45;
    d_sx[1]=8'h12; d_sx[0]=8'h23; d_sx[-1]=8'h34; d_sx[-2]=8'h45;
    d_ux[1]=8'h12; d_ux[0]=8'h23; d_ux[-1]=8'h34; d_ux[-2]=8'h45;
    z_sx[3]=8'h12; z_sx[2]=8'h23; z_sx[1]=8'h34; z_sx[0]=8'h45;
    z_ux[3]=8'h12; z_ux[2]=8'h23; z_ux[1]=8'h34; z_ux[0]=8'h45;
    a_sx[0]=8'h12; a_sx[1]=8'h23; a_sx[2]=8'h34; a_sx[3]=8'h45;
    a_ux[0]=8'h12; a_ux[1]=8'h23; a_ux[2]=8'h34; a_ux[3]=8'h45;
    p_sx[2]=8'h12; p_sx[3]=8'h23; p_sx[4]=8'h34; p_sx[5]=8'h45;
    p_ux[2]=8'h12; p_ux[3]=8'h23; p_ux[4]=8'h34; p_ux[5]=8'h45;
    n_sx[si]=v; d_sx[si]=v; z_sx[si]=v; a_sx[si]=v; p_sx[si]=v;
    n_ux[ui]=v; d_ux[ui]=v; z_ux[ui]=v; a_ux[ui]=v; p_ux[ui]=v;
    n_s=n_sx[-2]^n_sx[1]; n_u=n_ux[-2]^n_ux[1]; d_s=d_sx[1]^d_sx[-2]; d_u=d_ux[1]^d_ux[-2];
    z_s=z_sx[3]^z_sx[0]; z_u=z_ux[3]^z_ux[0]; a_s=a_sx[0]^a_sx[3]; a_u=a_ux[0]^a_ux[3];
    p_s=p_sx[2]^p_sx[5]; p_u=p_ux[2]^p_ux[5];
  end
endmodule
