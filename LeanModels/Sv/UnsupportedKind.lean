import Lean

namespace LeanModels.Sv

/-! The extractor and loader read the same plain-text refusal register. -/
private def unsupportedVocabulary : String :=
  include_str "../../extractors/sv/unsupported_kinds.txt"

private def vocabularyLines : List String := unsupportedVocabulary.splitOn "\n"

private def isDataLine (line : String) : Bool :=
  !line.isEmpty && !line.startsWith "#"

def literalUnsupportedKinds : List String :=
  vocabularyLines.filter (fun line => isDataLine line && !line.startsWith "@prefix ")

def dynamicUnsupportedPrefixes : List String :=
  vocabularyLines.filterMap (fun line =>
    if isDataLine line && line.startsWith "@prefix " then some (line.drop 8).toString else none)

def isKnownUnsupportedKind (kind : String) : Bool :=
  literalUnsupportedKinds.contains kind ||
    dynamicUnsupportedPrefixes.any (fun pfx => kind.startsWith pfx)

def ukEventTimeZero : String := "Event:time-zero"
def ukSchedulePreemptive : String := "Schedule:preemptive"
def ukSubroutineSymbolEmptyTask : String := "SubroutineSymbol:empty-task"
def ukNetSymbolNetZ : String := "NetSymbol:net-z"
def ukPortSymbolNetZ : String := "PortSymbol:net-z"
def ukIntegerLiteralUnsizedXZParametric : String := "IntegerLiteral:unsized-xz-parametric"
def ukConversionExpressionXZLiteralParametric : String := "ConversionExpression:xz-literal-parametric"
def ukConversionExpressionWidth : String := "ConversionExpression:width"
def ukSystemTaskReadmemh : String := "SystemTask:readmemh"
def ukSyntaxIdentifierUnresolved : String := "Syntax:Identifier:unresolved"

end LeanModels.Sv
