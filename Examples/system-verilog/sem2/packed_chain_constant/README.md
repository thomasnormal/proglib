# Packed-array member chain in a constant-context initializer

This clean-room source uses a packed struct containing a packed array and
selects one packed leaf through the parser-shaped member chain. IEEE
1800-2023 §§7.2 and 11.5.1 define the layout and selection. The ordinary
route now retains the chain and the initial assignment produces `y=0`.
