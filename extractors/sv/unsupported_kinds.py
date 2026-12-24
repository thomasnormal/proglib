"""SystemVerilog ``Unsupported`` vocabulary shared with Lean ingestion."""
from pathlib import Path

_VOCABULARY = Path(__file__).with_name("unsupported_kinds.txt")

def _read_vocabulary():
    literals = set()
    prefixes = []
    for raw in _VOCABULARY.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("@prefix "):
            prefixes.append(line[len("@prefix "):])
        else:
            literals.add(line)
    return frozenset(literals), tuple(prefixes)

LITERAL_UNSUPPORTED_KINDS, DYNAMIC_UNSUPPORTED_PREFIXES = _read_vocabulary()

def is_known_unsupported_kind(kind):
    return kind in LITERAL_UNSUPPORTED_KINDS or any(
        kind.startswith(prefix) for prefix in DYNAMIC_UNSUPPORTED_PREFIXES
    )
