# SystemVerilog parser dropped-field census

Measured 2026-12-03 against pyslang AST classes and `extractors/sv/extract.py`. The scope is the converted parser classes listed in `CLASSES`; inherited methods are excluded. A field absent from this table is read by the extractor or is not a public parser property.

| Parser node kind | Field not read by extractor | Disposition | Evidence |
|---|---|---|---|
| ProceduralBlockSymbol | `blocks` | review | field is exposed by pyslang but has no extractor read |
| ProceduralBlockSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `isSingleDriverBlock` | review | field is exposed by pyslang but has no extractor read |
| ProceduralBlockSymbol | `isType` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| ProceduralBlockSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| AssignmentExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| AssignmentExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| AssignmentExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| AssignmentExpression | `isLValueArg` | review | field is exposed by pyslang but has no extractor read |
| AssignmentExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |
| CallExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| CallExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| CallExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| CallExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |
| BinaryExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| BinaryExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| BinaryExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| BinaryExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |
| ConditionalExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| ConditionalExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| ConditionalExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| ConditionalExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `branchKind` | converted/refused | parser-native generate-shape routing or Unsupported |
| GenerateBlockSymbol | `compilation` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `compilationUnit` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `constructIndex` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `defaultNetType` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `externalName` | review | field is exposed by pyslang but has no extractor read |
| GenerateBlockSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `isType` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| GenerateBlockSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `driveStrength` | converted/refused | _continuous_assignment_has_strength emits continuous_strength or Unsupported |
| ContinuousAssignSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `isType` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| ContinuousAssignSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| PortSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| PortSymbol | `externalLoc` | review | field is exposed by pyslang but has no extractor read |
| PortSymbol | `isAnsiPort` | review | field is exposed by pyslang but has no extractor read |
| PortSymbol | `isNetPort` | review | field is exposed by pyslang but has no extractor read |
| PortSymbol | `isNullPort` | review | field is exposed by pyslang but has no extractor read |
| PortSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| PortSymbol | `isType` | metadata | source/provenance or parser query metadata |
| PortSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| PortSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| PortSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| PortSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `isType` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| VariableSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `compilation` | review | field is exposed by pyslang but has no extractor read |
| SubroutineSymbol | `compilationUnit` | review | field is exposed by pyslang but has no extractor read |
| SubroutineSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `defaultNetType` | review | field is exposed by pyslang but has no extractor read |
| SubroutineSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `isType` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `isVirtual` | review | virtual dispatch field is not read; function admission needs an explicit refusal or semantics |
| SubroutineSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `override` | review | field is exposed by pyslang but has no extractor read |
| SubroutineSymbol | `prototype` | review | prototype field is not read; callable admission needs an explicit refusal or semantics |
| SubroutineSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| SubroutineSymbol | `thisVar` | review | method receiver field is not read; callable admission needs an explicit refusal or semantics |
| SubroutineSymbol | `visibility` | review | visibility field is not read; callable admission needs an explicit refusal or semantics |
| ParameterSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `isBodyParam` | review | field is exposed by pyslang but has no extractor read |
| ParameterSymbol | `isPortParam` | review | field is exposed by pyslang but has no extractor read |
| ParameterSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `isType` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| ParameterSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| NetSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| NetSymbol | `driveStrength` | review | field is exposed by pyslang but has no extractor read |
| NetSymbol | `expansionHint` | review | field is exposed by pyslang but has no extractor read |
| NetSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| NetSymbol | `isType` | metadata | source/provenance or parser query metadata |
| NetSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| NetSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| NetSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| NetSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `arrayName` | review | field is exposed by pyslang but has no extractor read |
| InstanceSymbol | `arrayPath` | review | field is exposed by pyslang but has no extractor read |
| InstanceSymbol | `canonicalBody` | review | field is exposed by pyslang but has no extractor read |
| InstanceSymbol | `declaringDefinition` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `isInterface` | review | field is exposed by pyslang but has no extractor read |
| InstanceSymbol | `isScope` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `isType` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `isValue` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `nextSibling` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `randMode` | metadata | source/provenance or parser query metadata |
| InstanceSymbol | `sourceLibrary` | metadata | source/provenance or parser query metadata |
| ElementSelectExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| ElementSelectExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| ElementSelectExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| ElementSelectExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |
| ConversionExpression | `effectiveWidth` | review | field is exposed by pyslang but has no extractor read |
| ConversionExpression | `hasHierarchicalReference` | metadata | source/provenance or parser query metadata |
| ConversionExpression | `isConstCast` | review | field is exposed by pyslang but has no extractor read |
| ConversionExpression | `isImplicitString` | review | field is exposed by pyslang but has no extractor read |
| ConversionExpression | `isUnsizedInteger` | review | field is exposed by pyslang but has no extractor read |

`review` rows are explicit census findings. They require a follow-up semantic decision before the corresponding construct can be admitted. The iff guard that motivated this census was moved to `refused` in `parsePEvent` and is covered by `Examples/system-verilog/sem2/iff_event_refusal`.
