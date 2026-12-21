#!/usr/bin/env python3
"""Regression for native-runtime timeout classification in the C++ wall harness."""
import contextlib
import importlib.util
import io
import subprocess
import unittest
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / 'harness' / 'cpp_control_wall_test.py'
RUNNER = ROOT / '.lake' / 'build' / 'bin' / 'c-torture-run'


class ControlWallTimeoutTest(unittest.TestCase):
    def test_native_runtime_timeout_is_hung(self):
        spec = importlib.util.spec_from_file_location('cpp_control_wall_test', TARGET)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        module.RUNNER = RUNNER
        calls = []

        def fake_run(command, t=180):
            calls.append(command)
            if len(command) == 1:
                raise subprocess.TimeoutExpired(command, t)
            return subprocess.CompletedProcess(command, 0, '', '')

        output = io.StringIO()
        with mock.patch.object(module, 'run', side_effect=fake_run):
            with contextlib.redirect_stdout(output):
                result = module.main()
        self.assertIsNone(result)
        self.assertIn('0 MATCH rows, 4 HUNG rows', output.getvalue())
        self.assertEqual(len(calls), 8)


if __name__ == '__main__':
    unittest.main()
