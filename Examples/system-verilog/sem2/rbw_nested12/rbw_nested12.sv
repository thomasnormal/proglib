module rbw_nested12(input logic [11:0] c, input logic [11:0] a, output logic [11:0] y);
  logic [11:0] t;
  always_comb begin
        if (c[0]) begin
            t[0] = a[0];
        end else begin
            t[0] = a[0];
        end
            if (c[1]) begin
                t[1] = a[1];
            end else begin
                t[1] = a[1];
            end
                if (c[2]) begin
                    t[2] = a[2];
                end else begin
                    t[2] = a[2];
                end
                    if (c[3]) begin
                        t[3] = a[3];
                    end else begin
                        t[3] = a[3];
                    end
                        if (c[4]) begin
                            t[4] = a[4];
                        end else begin
                            t[4] = a[4];
                        end
                            if (c[5]) begin
                                t[5] = a[5];
                            end else begin
                                t[5] = a[5];
                            end
                                if (c[6]) begin
                                    t[6] = a[6];
                                end else begin
                                    t[6] = a[6];
                                end
                                    if (c[7]) begin
                                        t[7] = a[7];
                                    end else begin
                                        t[7] = a[7];
                                    end
                                        if (c[8]) begin
                                            t[8] = a[8];
                                        end else begin
                                            t[8] = a[8];
                                        end
                                            if (c[9]) begin
                                                t[9] = a[9];
                                            end else begin
                                                t[9] = a[9];
                                            end
                                                if (c[10]) begin
                                                    t[10] = a[10];
                                                end else begin
                                                    t[10] = a[10];
                                                end
                                                    if (c[11]) begin
                                                        t[11] = a[11];
                                                    end else begin
                                                        t[11] = a[11];
                                                    end
    y = t;
  end
endmodule
