"""Coverage checks for the shared SystemVerilog Unsupported vocabulary."""
import ast
import importlib.util
import json
import subprocess
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load_vocabulary():
    spec = importlib.util.spec_from_file_location("unsupported_kinds", HERE / "unsupported_kinds.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def extractor_literal_kinds(source):
    result = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id == "unsupported":
            value = next((kw.value for kw in node.keywords if kw.arg == "sv_kind"), None)
            if value is None and len(node.args) >= 3:
                value = node.args[2]
            if isinstance(value, ast.Constant) and isinstance(value.value, str):
                result.append((node.lineno, value.value))
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                if (isinstance(key, ast.Constant) and key.value == "sv_kind"
                        and isinstance(value, ast.Constant)
                        and isinstance(value.value, str)):
                    result.append((node.lineno, value.value))
    return result


def committed_envelope_kinds():
    root = HERE.parents[1]
    paths = subprocess.check_output(
        ["git", "-C", str(root), "ls-files", "--", "*.sv.json"],
        text=True,
    ).splitlines()
    result = []
    def walk(value, path):
        if isinstance(value, dict):
            if isinstance(value.get("sv_kind"), str):
                result.append((path, value["sv_kind"]))
            for child in value.values():
                walk(child, path)
        elif isinstance(value, list):
            for child in value:
                walk(child, path)
    for relative in paths:
        path = root / relative
        with path.open(encoding="utf-8") as stream:
            walk(json.load(stream), relative)
    return result

class UnsupportedVocabulary(unittest.TestCase):
    def test_extractor_literal_outputs_are_registered(self):
        vocabulary = load_vocabulary()
        unknown = [(line, kind) for line, kind in extractor_literal_kinds(
            (HERE / "extract.py").read_text(encoding="utf-8"))
            if not vocabulary.is_known_unsupported_kind(kind)]
        self.assertEqual([], unknown)

    def test_committed_envelopes_use_closed_vocabulary(self):
        vocabulary = load_vocabulary()
        unknown = [(path, kind) for path, kind in committed_envelope_kinds()
                   if not vocabulary.is_known_unsupported_kind(kind)]
        self.assertEqual([], unknown)

    def test_unknown_runtime_kind_is_retained(self):
        sys.path.insert(0, str(HERE))
        spec = importlib.util.spec_from_file_location("extract", HERE / "extract.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        marker = module.unsupported(None, object(), "FutureFrontend:kind")
        self.assertEqual("FutureFrontend:kind", marker["sv_kind"])
        self.assertFalse(load_vocabulary().is_known_unsupported_kind(marker["sv_kind"]))

if __name__ == "__main__":
    unittest.main()
