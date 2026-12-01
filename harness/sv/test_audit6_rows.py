import json
import unittest
from pathlib import Path

ROWS = Path(__file__).with_name("audit6_rows.json")


class Audit6Rows(unittest.TestCase):
    def test_int_min_rows_pin_value_and_nontermination(self):
        data = json.loads(ROWS.read_text())
        rows = {row["name"]: row for row in data["rows"]}
        near = rows["audit6_near_min"]
        self.assertEqual(near["kind"], "answer")
        self.assertEqual(near["iverilog"], "00000007,00000007,00000007")
        self.assertEqual(near["iverilog"], near["xcelium"])
        infinite = rows["audit6_inf_ge_min"]
        self.assertEqual(infinite["kind"], "refusal")
        self.assertEqual(infinite["refusal"], "ForLoopStatement")
        ovf = rows["audit6_ovf"]
        self.assertEqual(ovf["kind"], "answer")
        self.assertEqual(ovf["iverilog"], "00000000,00000000,00000000")
        self.assertEqual(ovf["xcelium"], "00000007,00000007,00000007")
        nested = rows["audit6_nest_same_ext"]
        self.assertEqual(nested["kind"], "refusal")
        self.assertEqual(nested["refusal"], "ForLoopStatement")
        for name in ("o3_param_f3", "o3_lparam_f3"):
            self.assertEqual(rows[name]["kind"], "answer")
            self.assertEqual(rows[name]["iverilog"], "00000007,00000007")
            self.assertEqual(rows[name]["iverilog"], rows[name]["xcelium"])
        self.assertEqual(rows["o3_gen_f3"]["kind"], "answer")
        self.assertEqual(rows["o3_gen_f3"]["iverilog"], "zz111111/zz000010/zz100000, w=18, e=1/0/1")
        self.assertEqual(rows["o3_gen_f3"]["xcelium"], "xxxxxx11/xxxxxx10/xxxxxx00, w=2, e=1/1/0")
        select = rows["x6_sel_f3"]
        self.assertEqual(select["kind"], "answer")
        self.assertEqual(select["iverilog"], "1,0")
        self.assertEqual(select["iverilog"], select["xcelium"])


if __name__ == "__main__":
    unittest.main()
