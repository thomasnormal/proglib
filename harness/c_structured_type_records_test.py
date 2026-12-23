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
    def test_probe_records_accepts_parser_envelope_and_array(self):
        rows = [{"kind": "StringLiteral", "offset": 0, "bytes": [97]}]
        self.assertEqual(extract.probe_records(rows, "string byte probe"), rows)
        document = {"probe_source_sha256": "a" * 64, "records": rows}
        self.assertEqual(extract.probe_records(document, "string byte probe"), rows)

    def test_probe_records_refuses_malformed_envelope(self):
        with self.assertRaises(SystemExit):
            extract.probe_records({"records": []}, "string byte probe")
        with self.assertRaises(SystemExit):
            extract.probe_records({"probe_source_sha256": "a" * 64,
                                   "records": {}}, "string byte probe")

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

    def test_record_layout_preserves_parser_fields(self):
        rows = [{
            "kind": "RecordLayout", "decl_id": "0x1", "offset": 0,
            "token_length": 28, "name": "Widget", "tag_kind": "struct",
            "size_bytes": 4, "alignment_bytes": 4,
            "fields": [{"name": "value", "offset_bits": 0,
                        "bitfield": False, "incomplete_array": False}],
        }]
        self.assertEqual(extract.structured_type_records(rows), rows)

    def test_malformed_record_field_refuses(self):
        with self.assertRaises(SystemExit):
            extract.structured_type_records([{
                "kind": "RecordLayout", "decl_id": "0x1", "offset": 0,
                "token_length": 28, "name": "Widget", "tag_kind": "struct",
                "size_bytes": 4, "alignment_bytes": 4,
                "fields": [{"name": "value", "offset_bits": -1,
                            "bitfield": False}],
            }])

    def test_bitfield_requires_nonnegative_width(self):
        with self.assertRaises(SystemExit):
            extract.structured_type_records([{
                "kind": "RecordLayout", "decl_id": "0x1", "offset": 0,
                "token_length": 28, "name": "Widget", "tag_kind": "struct",
                "size_bytes": 4, "alignment_bytes": 4,
                "fields": [{"name": "value", "offset_bits": 0,
                            "bitfield": True}],
            }])


if __name__ == "__main__":
    unittest.main()
