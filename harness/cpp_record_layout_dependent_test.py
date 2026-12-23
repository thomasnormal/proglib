#!/usr/bin/env python3
"""Check that dependent C++ layouts wait for a concrete instantiation."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
PATTERN_SOURCE = """#include <array>
#include <cstddef>
template <std::size_t N>
void scan(const std::array<std::array<int, 2>, N>& fields) {
  for (auto f : fields) (void)f;
}
"""


@unittest.skipUnless(os.environ.get("LEAN_C_RECORD_LAYOUT_PLUGIN"),
                     "set LEAN_C_RECORD_LAYOUT_PLUGIN to run the pinned probe")
class DependentRecordLayoutTests(unittest.TestCase):
    def _run_layout_probe(self, source, path_name="dependent.cpp"):
        clang = os.environ.get("LEAN_C_CLANGXX") or shutil.which("clang++")
        plugin = os.environ["LEAN_C_RECORD_LAYOUT_PLUGIN"]
        if not clang or not Path(plugin).is_file():
            self.skipTest("pinned Clang and record-layout plugin are unavailable")
        with tempfile.TemporaryDirectory(prefix="cpp-dependent-layout-") as temp:
            path = Path(temp) / path_name
            path.write_text(source)
            result = subprocess.run(
                [clang, "--no-default-config", "-std=c++23", "-fsyntax-only",
                 "-Xclang", "-load", "-Xclang", plugin,
                 "-Xclang", "-plugin", "-Xclang", "lean-c-record-layout",
                 str(path)], cwd=ROOT, capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("refuses dependent type", result.stderr)
        document = json.loads(result.stdout)
        rows = document.get("records") if isinstance(document, dict) else document
        self.assertIsInstance(rows, list)
        return rows

    def test_pattern_only_is_accepted_without_a_layout(self):
        rows = self._run_layout_probe(PATTERN_SOURCE)
        self.assertEqual([row for row in rows if row.get("kind") == "TypeLayout"], [])

    def test_each_instantiation_has_its_own_layout(self):
        source = """
#include <array>
#include <cstddef>
template <std::size_t N>
void scan() {
  std::array<int, N> local{};
  (void)local;
}
int main() {
  scan<2>();
  scan<5>();
}
"""
        rows = self._run_layout_probe(source)
        offset = source.index("std::array<int, N> local")
        layouts = [row for row in rows
                   if row.get("kind") == "TypeLayout" and row.get("offset") == offset]
        self.assertEqual(sorted(row["size_bytes"] for row in layouts), [8, 20])
        self.assertEqual(sorted(row["type"] for row in layouts),
                         ["std::array<int, 2UL>", "std::array<int, 5UL>"])

    def test_front_door_accepts_the_dependent_pattern(self):
        required = ("LEAN_C_STRING_BYTES_PLUGIN", "LEAN_C_FLOATING_BITS_PLUGIN",
                    "LEAN_C_STRUCTURED_TYPE_PLUGIN")
        if any(not os.environ.get(name) for name in required):
            self.skipTest("all parser plugins are required for front-door extraction")
        with tempfile.TemporaryDirectory(prefix="cpp-dependent-front-door-") as temp:
            source = Path(temp) / "repro.cpp"
            source.write_text(PATTERN_SOURCE)
            output = Path(temp) / "repro.json"
            env = os.environ.copy()
            env["LEAN_C_CLANG"] = env.get("LEAN_C_CLANGXX", env.get("LEAN_C_CLANG", "clang++"))
            result = subprocess.run(
                [sys.executable, "extractors/c/extract.py", "--lang", "c++",
                 "--std", "c++23", str(source), "-o", str(output)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            envelope = json.loads(output.read_text())
        self.assertEqual(envelope["language"], "cpp")
        self.assertEqual(len(envelope["translation_unit"]["decls"]), 1)

    def test_front_door_retains_a_namespace_and_its_function(self):
        required = ("LEAN_C_STRING_BYTES_PLUGIN", "LEAN_C_FLOATING_BITS_PLUGIN",
                    "LEAN_C_RECORD_LAYOUT_PLUGIN", "LEAN_C_STRUCTURED_TYPE_PLUGIN")
        if any(not os.environ.get(name) for name in required):
            self.skipTest("all parser plugins are required for front-door extraction")
        with tempfile.TemporaryDirectory(prefix="cpp-namespace-front-door-") as temp:
            source = Path(temp) / "namespace.cpp"
            source.write_text("namespace sample { int value() { return 7; } }\n")
            output = Path(temp) / "namespace.json"
            env = os.environ.copy()
            env["LEAN_C_CLANG"] = env.get("LEAN_C_CLANGXX", env.get("LEAN_C_CLANG", "clang++"))
            result = subprocess.run(
                [sys.executable, "extractors/c/extract.py", "--lang", "c++",
                 "--std", "c++23", str(source), "-o", str(output)],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            envelope = json.loads(output.read_text())
        declarations = envelope["translation_unit"]["decls"]
        self.assertEqual(len(declarations), 1)
        namespace = declarations[0]
        self.assertEqual(namespace["kind"], "NamespaceDecl")
        self.assertEqual(namespace["name"], "sample")
        self.assertEqual([(decl["kind"], decl["name"])
                          for decl in namespace["decls"]],
                         [("FunctionDecl", "value")])


if __name__ == "__main__":
    unittest.main()
