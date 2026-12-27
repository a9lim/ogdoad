# `src/games/` editing guide

This pillar implements combinatorial games and checked bridges to scalar,
forms, and integral structures. A game value is not automatically a scalar
ring element.

## Map

| path | responsibility |
| --- | --- |
| `grundy.rs`, `kernel.rs` | finite impartial evaluation and P/N kernels |
| `octal.rs` | finite octal moves and checked Guy--Smith normal-play certificates |
| `misere.rs` | bounded misere quotient machinery |
| `loopy/` | finite cyclic impartial and partizan graphs, and certifying retrograde outcomes |
| `partizan.rs`, `piecewise.rs` | short partizan values and `Pl` piecewise-linear thermograph walls |
| `arena.rs` | hash-consed canonical short games with persistent order, sum, and negation memos and a step budget |
| `number_game.rs`, `nimber_game.rs` | number- and nimber-valued game subclasses |
| `coin_turning.rs` | turning games and nim-product oracle |
| `hackenbush.rs` | one graph with partizan, surreal, and all-green nim evaluators |
| `heating.rs`, `thermography.rs`, `tropical_thermography.rs` | cooling/heating, Norton operations, thermographs, tropical comparison |
| `atomic_weight.rs` | all-small atomic weight |
| `lexicode.rs` | mex/turning-game construction of binary and nim lexicodes |
| `witt_fifo.rs`, `brown_selector.rs` | weighted-source quadratic arenas and the intrinsic Brown selector |
| `game_exterior/` | exterior algebra of the game group and checked local Clifford data |

## Category boundaries

- Short games under disjunctive sum form an abelian group, not a commutative
  ring. The exterior algebra over `Integer` is valid; a generic Clifford
  scalar structure on all games is not.
- `Game` is an acyclic `Arc` tree. Cyclic positions belong in `LoopyGraph` or
  `LoopyPartizanGraph`; thermography is finite short-game machinery.
- `NumberGame` and `NimberGame` expose genuine field-like subclasses with their
  own arithmetic. Their multiplication doesn't extend to arbitrary games,
  which form only an abelian group.
- `GameClifford::with_quadratic_data` validates data on a chosen finitely
  generated subgroup: every supplied relation must be null in the game group
  and polar-radical. It does not provide ambient-coherent nonzero torsion data;
  the paper proves such data collapse under the stated coherence hypotheses.

## Operational conventions

- Canonical `Display` is the public rendering. `structural_string` fingerprints
  a supplied tree; `canonical_string` reduces first and is a value key.
- `nim_mul_mex` is the exponential game-definition oracle for small values.
  Computation goes through algebraic nim multiplication.
- `nim_moves(&Vec<u128>)` intentionally matches a generic `Fn(&P)` signature.
- Outcome certificates label every turn-state with a verdict, rank, and chosen
  move under normal or misère play; `verify_outcome_certificate` checks local
  conditions only and is independent of the solver, which is what lets it
  catch the solver's mistakes.
- Guy--Smith certificates recompute their exact finite Grundy prefix and prove
  the supplied eventual period, not period discovery or minimality. They are
  normal-play certificates and do not certify a misere quotient.
- `GameArena` must agree with `Game::canonical`, `le`, `add`, and `neg`; its
  tests use those as independent oracles. Memo entries are inserted only after
  a result is complete, so budget exhaustion never leaves a wrong entry.
  Metered operations charge before they recurse or scan supplied input.
  Number values are exact dyadics with an `i128` numerator and `k <= 126`;
  anything outside that range is `ArenaError::NumberOutOfRange`, never a panic
  or an approximation. Its private dyadic arithmetic is checked against
  `Rational` and `Surreal` oracles.
- Atomic weight's integer branch compares raw option games; a maximum of
  rounded option weights is a different computation.
- `Pl` thermograph walls do not implement `Semiring` because they lack a
  representable infinite identity. Law tests belong to `Tropical<MaxPlus>` and
  `Tropical<MinPlus>`.
- Direct and tropical thermography share one cooling tail, and golden tests
  pin their equality.

## Research boundaries

- The pass-free weighted-source Witt--FIFO construction realizes finite
  `F_2`-valued quadratic zero sets in impartial normal play. It uses a public
  matching frame.
- General isolated-dummy FIFO linking remains open. Bounded graph censuses are
  evidence only.
- Abstract finite misère-quotient realization is characterized by valid
  transition tables. The open front is realization by natural heap rulesets,
  especially finite-code octal games, plus the exact quotient of misère
  Grundy's game. Bounded test signatures are evidence only.
- The intrinsic Brown selector is one partizan game, not a synchronized product
  of two arenas.
- Thermography's option folds and cooling are tropical, but freezing is not and
  the thermograph is not a congruence for sums. The thermography paper rules
  out a faithful Newton-style graded ring; the comparison with valued-field
  Newton polygons is an analogy, not an identification.

## Verification

Run focused game-law/golden tests and `cargo test -p ogdoad`. For changes to a
paper theorem, also build the relevant Lean module and paper. Bounded search
code exposes its budget and tells exhaustion apart from a mathematical negative
result, since conflating them turns a timeout into a false theorem.
