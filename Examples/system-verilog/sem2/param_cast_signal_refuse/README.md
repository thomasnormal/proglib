# Parameter-dependent explicit cast

This fixture isolates an explicit size cast whose width is a module parameter
in a value expression. IEEE 1800-2023 §§6.24.1 and 11.4.5 require the cast to
use the instantiated parameter width. The approved Slang envelope retains the
source-shaped width expression, and canonical E evaluates it at each parameter
point rather than using the default-point width. The receipt covers known and
x/z operands at P = 1, 2, 4, 5, and 8.
