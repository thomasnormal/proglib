# Generated instance output packed slices

This neutral fixture checks generated child instances driving packed output
slices through descending indexed (`-:`), ascending indexed (`+:`), and
constant range targets.  The two generate loops use N=2 and N=3.  The
part-select geometry follows IEEE 1800-2023 §§11.5.1 and 23.3.3, while each
port connection remains the continuous driver from the child output to the
parent target.
