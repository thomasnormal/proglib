# Primitive input written by an initial process

This neutral regression exercises a two-input primitive whose inputs are
written by a time-zero `initial` process. The canonical E route refuses the
shape because its startup executor does not replay the primitive after the
Active-region writes. The refusal cites IEEE 1800-2023 §§4.4-4.7 and 28.
