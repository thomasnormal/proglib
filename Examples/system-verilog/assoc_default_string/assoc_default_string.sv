/*
:name: assoc_default_string
:description: IEEE 1800-2023 §7.8 declared defaults for finite string-key associative cells
:tags: 7.8 associative array default delete exists num conversion
:type: simulation
// Expected transcript includes: SEEDED=3 NUM=1 EXISTS=1,
// SEEDED_DELETE=-2 NUM=0, DEFAULT=5 NUM=0, WRITTEN=9 NUM=1,
// DELETE=5 NUM=0, EXISTS=0, CONVERT=-2.
*/
module assoc_default_string;
  int data[string] = '{default: 5};
  logic signed [3:0] narrow[string] = '{default: -2};
  logic signed [3:0] seeded[string] = '{"seed": 3, default: -2};
  initial begin
    if (seeded["seed"] == 3 && seeded.exists("seed") && seeded.num() == 1 &&
        seeded["missing"] == -2)
      $display("SEEDED=3 NUM=1 EXISTS=1");
    else
      $display("FAIL SEEDED");

    seeded.delete("seed");
    if (!seeded.exists("seed") && seeded.num() == 0 && seeded["seed"] == -2)
      $display("SEEDED_DELETE=-2 NUM=0");
    else
      $display("FAIL SEEDED_DELETE");

    if (data["missing"] == 5 && data.num() == 0)
      $display("DEFAULT=5 NUM=0");
    else
      $display("FAIL DEFAULT");

    data["missing"] = 9;
    if (data.exists("missing") && data.num() == 1 && data["missing"] == 9)
      $display("WRITTEN=9 NUM=1");
    else
      $display("FAIL WRITE");

    data.delete("missing");
    if (data["missing"] == 5 && data.num() == 0)
      $display("DELETE=5 NUM=0");
    else
      $display("FAIL DELETE");

    if (!data.exists("missing"))
      $display("EXISTS=0");
    else
      $display("FAIL EXISTS");

    if (narrow["missing"] == -2)
      $display("CONVERT=-2");
    else
      $display("FAIL CONVERT");
    $finish;
  end
endmodule
