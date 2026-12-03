# Loop in an automatic function

This clean-room source keeps an automatic input-only function with a typed
local accumulator and a bounded parser-shaped `for` loop. Canonical E executes
the retained declaration, loop initialization, condition, body, step, and
return under IEEE 1800-2023 §§12.7.1 and 13.4. The receipt covers zero, one,
several, and all iterations plus x/z input bits.
