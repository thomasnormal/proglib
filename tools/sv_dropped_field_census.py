#!/usr/bin/env python3
"""Census parser fields on the Slang Python AST classes converted by extract.py.

The report is intentionally field-level.  Methods and inherited object metadata
are excluded.  A field is ``read`` when its name occurs in extract.py's parser
accesses.  The reviewed disposition table is kept in the report output.
"""
from pathlib import Path
import inspect
import pyslang.ast as ast

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "extractors/sv/extract.py").read_text()
CLASSES = [
    "SignalEventControl", "TimedStatement", "ProceduralBlockSymbol",
    "AssignmentExpression", "ExpressionStatement", "CallExpression",
    "BinaryExpression", "ConditionalExpression", "CaseStatement",
    "ForLoopStatement", "GenerateBlockSymbol", "ContinuousAssignSymbol",
    "PortSymbol", "VariableSymbol", "SubroutineSymbol", "ParameterSymbol",
    "NetSymbol", "InstanceSymbol", "ElementSelectExpression",
    "ConversionExpression", "ConditionalStatement",
]
# Fields that are absent from the source access scan but have a reviewed
# disposition.  ``metadata`` means source/provenance or a parser query method
# with no language meaning in the envelope.  ``refused`` means the construct's
# surrounding converter emits Unsupported before the field can affect E.
DISPOSITION = {
    ("ContinuousAssignSymbol", "driveStrength"): ("converted/refused", "_continuous_assignment_has_strength emits continuous_strength or Unsupported"),
    ("GenerateBlockSymbol", "branchKind"): ("converted/refused", "parser-native generate-shape routing or Unsupported"),
    ("SubroutineSymbol", "isVirtual"): ("review", "virtual dispatch field is not read; function admission needs an explicit refusal or semantics"),
    ("SubroutineSymbol", "visibility"): ("review", "visibility field is not read; callable admission needs an explicit refusal or semantics"),
    ("SubroutineSymbol", "prototype"): ("review", "prototype field is not read; callable admission needs an explicit refusal or semantics"),
    ("SubroutineSymbol", "thisVar"): ("review", "method receiver field is not read; callable admission needs an explicit refusal or semantics"),
}
METADATA = {"bad", "sourceRange", "syntax", "kind", "location", "lexicalPath",
            "hierarchicalPath", "parentScope", "declaringDefinition", "sourceLibrary",
            "nextSibling", "isDeclaredBefore", "isScope", "isType", "isValue",
            "randMode", "isEquivalentTo", "eval", "evalLValue", "visit",
            "getSymbolReference", "hasHierarchicalReference"}

def fields(cls):
    out=[]
    for name in dir(cls):
        if name.startswith("_"):
            continue
        try: value = getattr(cls, name)
        except Exception: continue
        if isinstance(value, property): out.append(name)
    return out

def main():
    rows=[]
    for cname in CLASSES:
        cls=getattr(ast,cname)
        for field in fields(cls):
            # Parser reads are conservative.  Direct dot and getattr accesses
            # both count, as does a field-name dispatch in extract.py.
            read = (f".{field}" in SOURCE or f'"{field}"' in SOURCE)
            if read: continue
            key=(cname,field)
            if key in DISPOSITION:
                status, evidence=DISPOSITION[key]
            elif field in METADATA:
                status, evidence="metadata", "source/provenance or parser query metadata"
            else:
                status, evidence="review", "field is exposed by pyslang but has no extractor read"
            rows.append((cname,field,status,evidence))
    print("# SystemVerilog parser dropped-field census")
    print()
    print("Measured 2026-12-03 against pyslang AST classes and `extractors/sv/extract.py`. The scope is the converted parser classes listed in `CLASSES`; inherited methods are excluded. A field absent from this table is read by the extractor or is not a public parser property.")
    print()
    print("| Parser node kind | Field not read by extractor | Disposition | Evidence |")
    print("|---|---|---|---|")
    for row in rows:
        print("| %s | `%s` | %s | %s |" % row)
    print()
    print("`review` rows are explicit census findings. They require a follow-up semantic decision before the corresponding construct can be admitted. The iff guard that motivated this census was moved to `refused` in `parsePEvent` and is covered by `Examples/system-verilog/sem2/iff_event_refusal`.")

if __name__ == "__main__": main()
