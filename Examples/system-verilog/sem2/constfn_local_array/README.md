# Local unpacked array in a constant function

This neutral source exercises an automatic constant function that copies a
package unpacked-array formal into an unpacked local array and reads both local
array elements under IEEE 1800-2023 §§7.4 and 13.4.3. The canonical-E receipt
retains the source-shaped function and binds `P_OK=1` through the source-shaped
evaluator. This fixture claims no simulator value. Icarus 13.0 rejects unpacked
array parameters at elaboration, and no Xcelium row is included in this receipt.
