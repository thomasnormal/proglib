#!/usr/bin/env python3
"""Keep parser probes alive on dependent C++ template types."""

import json
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


SOURCE = """\
template<class T> struct Holder { decltype(T::value) field; };
template<class T> unsigned measure() { return sizeof(T); }
template<int N> struct Pool { struct Block { decltype(N) field; }; };
int main() { return 0; }
"""


class ProbeGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.clang = os.environ.get("LEAN_C_CLANGXX") or os.environ.get("LEANCPP_CLANG")
        cls.record_plugin = os.environ.get("LEAN_C_RECORD_LAYOUT_PLUGIN")
        cls.structured_plugin = os.environ.get("LEAN_C_STRUCTURED_TYPE_PLUGIN")
        if not (cls.clang and cls.record_plugin and cls.structured_plugin):
            raise unittest.SkipTest("pinned C++ parser probe toolchain is not configured")

    def test_dependent_template_types_do_not_crash_probes(self):
        with tempfile.TemporaryDirectory(prefix="cpp-probe-guard-") as directory:
            source = Path(directory) / "dependent.cpp"
            source.write_text(SOURCE, encoding="utf-8")
            record = subprocess.run(
                [self.clang, "--no-default-config", "-std=c++23", "-fsyntax-only",
                 "-Xclang", "-load", "-Xclang", self.record_plugin,
                 "-Xclang", "-plugin", "-Xclang", "lean-c-record-layout", str(source)],
                capture_output=True, text=True, timeout=120)
            self.assertEqual(record.returncode, 0, record.stderr)
            json.loads(record.stdout)
            structured = subprocess.run(
                [self.clang, "--no-default-config", "-std=c++23", "-fsyntax-only",
                 "-Xclang", "-ast-dump=json", "-Xclang", "-load", "-Xclang",
                 self.structured_plugin, "-Xclang", "-add-plugin", "-Xclang",
                 "lean-c-structured-types", str(source)],
                capture_output=True, text=True, timeout=120)
            self.assertEqual(structured.returncode, 0, structured.stderr)
            self.assertIn("LEAN_C_STRUCTURED_TYPES=", structured.stderr)

    def test_header_string_offsets_do_not_join_to_main_file(self):
        path = Path(__file__).resolve().parents[1] / "c" / "extract.py"
        spec = importlib.util.spec_from_file_location("c_extract_probe_test", path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        extractor = module.Extractor("main.cpp", "", string_bytes={})
        node = {
            "kind": "StringLiteral",
            "value": '"header"',
            "type": {"qualType": "const char[7]"},
            "range": {"begin": {"offset": 10969,
                                  "includedFrom": {"file": "main.cpp"}}},
        }
        result = extractor.e_StringLiteral(node)
        self.assertNotIn("decoded_bytes", result)


if __name__ == "__main__":
    unittest.main()
