#!/usr/bin/env python3
"""Schema checks for the parser-native structured-type channel."""

import importlib.util
import pathlib
import unittest


ROOT = pathlib.Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("c_extract", ROOT / "extractors/c/extract.py")
extract = importlib.util.module_from_spec(spec)
spec.loader.exec_module(extract)


class StructuredTypeRecordTests(unittest.TestCase):
    def test_layout_rows_are_validated_and_excluded_from_semantic_rows(self):
        rows = [
            {"kind": "TypeLayout", "decl_id": "0x1", "offset": 0,
             "size_bytes": 4, "alignment_bytes": 4,
             "constant_layout": True, "token_length": 1, "type": "int"},
            {"kind": "StructuredType", "decl_id": "0x1", "offset": 0,
             "type": {"kind": "builtin", "name": "int"}},
        ]
        self.assertEqual(extract.structured_type_records(rows), rows[1:])

    def test_malformed_layout_row_refuses(self):
        with self.assertRaises(SystemExit):
            extract.structured_type_records([{
                "kind": "TypeLayout", "decl_id": "0x1", "offset": 0,
                "size_bytes": -1, "alignment_bytes": 4,
                "constant_layout": True, "token_length": 1, "type": "int",
            }])


if __name__ == "__main__":
    unittest.main()
