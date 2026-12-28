import json
import os
import stat
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import ci_build_group
import ci_target_groups


class BuildGroupTests(unittest.TestCase):
    def test_records_each_finished_target(self):
        with tempfile.TemporaryDirectory() as root:
            root = Path(root)
            lake = root / "lake"
            lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
            log_dir = root / "logs"
            results = root / "results.json"
            with mock.patch.dict(os.environ, {"PATH": str(root)}, clear=False):
                self.assertEqual(ci_build_group.build_group(
                    ["a.lean", "b.lean"], log_dir, results), 0)
            rows = json.loads(results.read_text(encoding="utf-8"))
            self.assertEqual([row["target"] for row in rows], ["a.lean", "b.lean"])
            self.assertTrue(all(row["status"] == "pass" for row in rows))
            self.assertTrue((log_dir / "0000.log").exists())
            self.assertTrue((log_dir / "0001.log").exists())

    def test_records_peak_rss_from_target_log(self):
        with tempfile.TemporaryDirectory() as root_name:
            root = Path(root_name)
            lake = root / "lake"
            lake.write_text("#!/bin/sh\necho compiler-diagnostic >&2\nexit 1\n",
                            encoding="utf-8")
            lake.chmod(lake.stat().st_mode | stat.S_IXUSR)
            log_dir = root / "logs"
            results = root / "results.json"
            with mock.patch.dict(os.environ, {"PATH": str(root)}, clear=False), \
                 mock.patch.object(ci_build_group.subprocess, "run") as run:
                def fake_run(command, stdout, stderr, check):
                    stdout.write("compiler says ci_build_group_peak_rss_kb=1\n")
                    stdout.write("ci_build_group_peak_rss_kb=1\n")
                    stdout.write("ci_build_group_peak_rss_kb=12345\n")
                    return subprocess.CompletedProcess(command, 1)
                run.side_effect = fake_run
                self.assertEqual(ci_build_group.build_group(
                    ["bad.lean"], log_dir, results), 1)
                self.assertEqual(run.call_args.args[0][0], ci_build_group.sys.executable)
            rows = json.loads(results.read_text(encoding="utf-8"))
            self.assertEqual(rows[0]["peak_rss_kb"], 12345)
            self.assertIn("compiler says ci_build_group_peak_rss_kb=1", (log_dir / "0000.log").read_text())

    def test_interrupted_group_keeps_finished_results(self):
        with tempfile.TemporaryDirectory() as root_name:
            root = Path(root_name)
            log_dir = root / "logs"
            results = root / "results.json"
            interrupted = [subprocess.CompletedProcess([], 0), KeyboardInterrupt()]
            with mock.patch.object(ci_build_group.subprocess, "run",
                                   side_effect=interrupted):
                with self.assertRaises(KeyboardInterrupt):
                    ci_build_group.build_group(["a.lean", "b.lean"], log_dir, results)
            rows = json.loads(results.read_text(encoding="utf-8"))
            self.assertEqual([row["target"] for row in rows], ["a.lean"])
            self.assertTrue((log_dir / "0000.log").exists())
            self.assertTrue((log_dir / "0001.log").exists())


class TargetGroupTests(unittest.TestCase):
    def test_system_verilog_groups_partition_targets(self):
        groups = [group for group in ci_target_groups.groups()
                  if group["lane"] == "sv"]
        targets = [target for group in groups for target in group["targets"]]
        expected = sorted(str(path) for path in Path("Examples/system-verilog").rglob("*.lean"))
        self.assertEqual(sorted(targets), expected)
        self.assertEqual(len(targets), len(set(targets)))
        self.assertTrue(any(group["id"].endswith("trace-proof") for group in groups))
        self.assertTrue(any(group["id"].endswith("noisy-mul-generate-agree") for group in groups))
        ordinary = [group for group in groups if "-shard-" in group["id"]]
        self.assertEqual(len(ordinary), ci_target_groups.SV_SHARD_COUNT)
        self.assertLessEqual(max(len(group["targets"]) for group in ordinary), 84)


if __name__ == "__main__":
    unittest.main()
