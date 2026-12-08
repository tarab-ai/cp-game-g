# Lean formalisation of game G

Lean 4.36.0, Mathlib v4.36.0. Build: `lake exe cache get && lake build`.

`GameG.lean` proves the classification of the paper (`../paper/paper.pdf`, Theorem 1):

    theorem GameG.classification (n : ℕ) (hn : 0 < n) : GLose n ↔ LG n

where `GLose` is the set of losing positions, defined by well-founded recursion from the move
relation `GMove`, and `LG` is the set described in Theorem 1. No `sorry`; the theorem depends
only on the axioms propext, Classical.choice and Quot.sound (the file ends with
`#print axioms GameG.classification`).

The proof follows Sections 3 and 4 of the paper: `key1`, `key_prime`, `key4a`, `key_two`,
`key_three`, `key_eight`, `key_eighteen`, `key_pow3` (no move from the set into the set) and
`key5b`, `key4b`, `key2b`, `key0b`, `key3b` (a move into the set from outside).
