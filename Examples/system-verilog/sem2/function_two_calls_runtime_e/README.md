# Two automatic function calls in one expression

This clean-room source retains two calls to the same automatic input-only
function as separate parser-shaped expression nodes under a bitwise XOR. The
canonical evaluator allocates a fresh activation for each call and evaluates
both operands with the ordinary four-state expression semantics under IEEE
1800-2023 §§11.4.3 and 13.4. The receipt covers known and x/z arguments.
