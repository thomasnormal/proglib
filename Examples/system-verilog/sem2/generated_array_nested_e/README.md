# Nested genvar-indexed packed select

This clean-room fixture exercises a generated process that reads a packed bit
from an element of a fixed unpacked array and then feeds that selected value
back into another generated array element. IEEE 1800-2023 §§7.4 and 27.4
require the parser-shaped array and packed selects to retain their source
meaning. The ordinary canonical-E route loads and runs the nested shape with
known and x/z inputs.
