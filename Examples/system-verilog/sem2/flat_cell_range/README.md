# Simple packed ranges on fixed unpacked cells

IEEE 1800-2023 §§7.4 and 11.5.1 use the packed declaration's labels.
At P = 4, both `d[0][P+1:P]` on [8:1] and `b[0][P:P+1]` on [1:8]
read physical bits 4 and 3. For input 10011001 the expected result is 11.
Treating the descending labels as offsets instead produces 01.

The symbolic bounds stay on the cell's ArraySel until the parameter is
bound. The literal controls already carry offsets 4 and 3 in their PartSel.
Mapping those offsets through the declaration a second time would change
the result for the one-hot inputs.
