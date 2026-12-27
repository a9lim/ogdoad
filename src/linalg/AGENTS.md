# `src/linalg/` editing guide

Crate-private algebraic and unit-pivot linear algebra shared across the
scalar, Clifford, forms, games, and Weyl pillars. Results are exact when the
scalar backend is exact and inherit a precision backend's semantics otherwise.

| file | responsibility |
| --- | --- |
| `f2.rs` | `nim_rank`: rank of raw `u128` nimber rows over `F_(2^128)` |
| `field.rs` | generic unit-pivot rank, square solves, inverse matrices, and nullspaces |
| `integer.rs` | exact integer relation-row normalization, vector reduction, Smith invariant factors, and gcd/factorization helpers |
| `mod.rs` | crate-private exports |

What holds here:

- The module is crate-private; public APIs return domain-specific records.
- Rectangular dimensions are validated before indexing.
- Elimination uses backend-native scalar operations and fails explicitly on a
  nonunit pivot. Generic elimination has no floating tolerances or silent rank
  guesses: over exact scalars either would turn a rank into a guess.
- Where an algorithm promises row/column transformation witnesses, callers
  rely on them.
- `usize` is appropriate for dimensions and indices; mathematical integer
  entries and public invariants follow the repository's `u128`/`i128` rule.
- Each elimination path has a small independent matrix oracle or
  reconstruction test, and then the core test and Clippy gates.
