# package_enum_explicit_cast_e

This fixture exercises IEEE 1800-2023 §6.24.1 explicit sized conversion of
package enum constants in localparam constant expressions, together with the
same conversion on a runtime four-state input. The admitted route preserves the
known package-enum value and the x/z bits of the runtime operand.
