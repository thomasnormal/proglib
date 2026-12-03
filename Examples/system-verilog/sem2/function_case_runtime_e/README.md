# Plain case in an automatic function

This clean-room source keeps a plain parser-shaped `case` statement inside an
automatic input-only function. The runtime evaluator executes the declaration,
case arms, default arm, and return through the retained nodes under IEEE
1800-2023 §§12.5 and 13.4. The canonical receipt covers exact matches,
default selection, and x/z arguments.
