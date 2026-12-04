# Parameter-dependent explicit cast refusal

This fixture isolates an explicit size cast whose width is a module parameter
in a value expression. IEEE 1800-2023 §§6.24.1 and 11.4.5 require the cast to
use the instantiated parameter width. The envelope cannot retain that width
expression yet, so canonical E refuses `ConversionExpression:parameter-dependent-width`
for every parameter point rather than using the default-point width.
