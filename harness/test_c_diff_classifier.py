#!/usr/bin/env python3
"""Classifier regressions for C extraction failures."""

import importlib.util
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("c_diff_test", ROOT / "harness" / "c_diff_test.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class ExtractionFailureClassificationTests(unittest.TestCase):
    def test_missing_optional_plugin_is_extraction_for_refusal_row(self):
        kind, _ = MODULE._classify_extraction_failure(
            "refuse", None, "LEAN_C_RECORD_LAYOUT_PLUGIN does not name a plugin file")
        self.assertEqual(kind, "EXTRACT")

    def test_plugin_crash_is_extraction_for_refusal_row(self):
        kind, _ = MODULE._classify_extraction_failure(
            "refuse", None, "record layout probe rejected plugin: crashed")
        self.assertEqual(kind, "EXTRACT")

    def test_declared_parser_refusal_is_refuse_for_refusal_row(self):
        kind, _ = MODULE._classify_extraction_failure(
            "refuse", "C23 bound evaluation order is unspecified",
            "extract.py: C23 bound evaluation order is unspecified",
            parser_refusal=True)
        self.assertEqual(kind, "REFUSE")

    def test_declared_parser_refusal_mismatch_is_divergence(self):
        kind, _ = MODULE._classify_extraction_failure(
            "refuse", "C23 bound evaluation order is unspecified",
            "extract.py: C23 different refusal", parser_refusal=True)
        self.assertEqual(kind, "DIVERGE")

    def test_matching_parser_refusal_is_refuse_for_extract_row(self):
        kind, _ = MODULE._classify_extraction_failure(
            "extract", "C23 unsupported construct", "C23 unsupported construct")
        self.assertEqual(kind, "REFUSE")

    def test_wrong_parser_refusal_is_divergence_for_extract_row(self):
        kind, _ = MODULE._classify_extraction_failure(
            "extract", "C23 unsupported construct", "different parser refusal")
        self.assertEqual(kind, "DIVERGE")


if __name__ == "__main__":
    unittest.main()
