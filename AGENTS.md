# AGENTS.md — Ogdoad's architecture and boundaries

This file records only the current architecture, mathematical boundaries, and
verification contract. Public orientation lives in `README.md`, research
statements in `docs/OPEN.md` and the papers, and detailed module notes in each
pillar's `AGENTS.md`.

## Where the detail lives

Each subsystem has notes of its own, which carry what this file leaves out:

| scope | instructions |
| --- | --- |
| scalars | `src/scalar/AGENTS.md` |
| Clifford engine and GA | `src/clifford/AGENTS.md` |
| forms and invariants | `src/forms/AGENTS.md` |
| integral forms and lattices | `src/forms/integral/AGENTS.md` |
| games | `src/games/AGENTS.md` |
| Weyl algebras | `src/weyl/AGENTS.md` |
| shared linear algebra | `src/linalg/AGENTS.md` |
| ruleset language | `grundy/docs/spec.md` and `grundy/docs/implementation.md` |
| Lean | `formal/README.md` |

Mathematical claims rest on the relevant live paper and `docs/OPEN.md`. Git history is the historical record; current docs do not carry
changelogs.

## Architecture

Ogdoad is a pure-Rust math library with no dependencies. The five public
pillars are `scalar`, `clifford`, `forms`, `games`, and `weyl`; `linalg` is
crate-private. Their public modules re-export children shallowly.

- `scalar/` groups coefficient worlds by place and exactness.
- `forms/` groups classification theory by characteristic, then adds Witt,
  Springer, local--global, Hermitian/symplectic, and integral layers.
- `clifford/` owns metrics, multivectors, products, and metric-dependent GA.
- `games/` is separate from scalar arithmetic except where a genuine
  commutative scalar subclass or checked bridge exists.
- `weyl/` owns finite-support PBW algebras attached to alternating commutator
  forms; it shares scalar and symplectic-form infrastructure without reusing
  the finite Clifford blade representation, which it consumes only in the
  characteristic-two central-fibre bridge.
- `grundy/` is an unpublished workspace crate depending only on Ogdoad's public
  API.
- `formal/` is a separately pinned Lean project. It proves named components
  and selected end-to-end finite constructions; paper-level syntheses must
  state what Lean does and does not check.

## Mathematical invariants

1. **A Clifford scalar is a commutative ring.** Arbitrary partizan games form
   only an abelian group, so "a Clifford algebra over all games" would
   misdescribe the project.
2. **`Metric` keeps `q`, `b`, and optional `a` distinct.** In characteristic
   two, `q[i] = e_i^2` is independent of the alternating polar data
   `b[(i,j)] = e_i e_j + e_j e_i`. `a[(i,j)]` records the ordered contraction
   for a general bilinear metric. Metrics come from `Metric::new`,
   `diagonal`, `grassmann`, or `general`, which check their pairs; the fields
   are crate-private, and a struct literal inside the crate skips the checks.
3. **Signs use `Scalar::neg`.** Generic product code doesn't branch on
   characteristic or inject a literal `-1`, since `neg` is already right in
   every characteristic; in characteristic two it is the identity.
4. **Backend limitations are part of the API.** Precision models, finite
   representations, unsupported field parameters, and checked ordinal escape
   boundaries return or refuse exactly as documented, since a silent default
   would hand the caller a wrong answer that looks right.
5. **Fixed-width mathematical payloads are `u128`/`i128`.** `usize` is for
   dimensions, indices, in-memory counts, and ABI hooks.
6. **Weyl PBW exponents are not Clifford blades.** Weyl algebras are
   infinite-dimensional and use checked `u128` multidegrees. Positive-
   characteristic centers and non-faithful polynomial actions remain explicit.

## Claim levels

Every claim sits at one of four levels:

- **standard/cited:** an external theorem with an academic citation;
- **implemented and tested:** a property exercised by tests or an
  exact certificate;
- **proved here:** a paper theorem, with the Lean boundary stated separately;
- **open:** an explicit conjecture or constructive/classification problem in
  `docs/OPEN.md`.

A finite census, source-pinned table, experimental script, or Lean definition
of a proposition stays at its own level: none of them is a universal theorem.

The current open fronts are exactly:

- arbitrary-graph isolated-dummy FIFO linking;
- boundedness and possible values of transfinite nim excess, including the
  remaining ordinary, cubic, exceptional, and singleton-even selected-order
  questions; the piecewise `0/1/4` rule is disproved by synchronized towers;
- natural-ruleset realization of finite misère quotients, including the exact
  quotient of misère Grundy's game.

In particular, the Gold--Arf construction uses the proved
matching-plus-isolates theorem and does not depend on general FIFO linking.
The full `On_2` classification is a mathematical theorem after scalar
extension; it does not make the finite `Nimber(u128)` backend algebraically
closed or make the partial `Ordinal` backend construct every root.
Quasi-linear multiplication in canonical finite-nimber coordinates has an
explicit proved transform; its arbitrary-width implementation and crossover
measurement are engineering work in `docs/ROADMAP.md`.

## Code conventions

- Rust 2021; AGPL-3.0-or-later.
- The library is pure Rust with no runtime dependencies.
- Generic code goes through the existing trait layer (`Scalar`, exactness
  markers, `Valued`, `ResidueField`, `FieldExtension`) rather than
  backend-specific branches, so a new backend inherits it.
- Concrete scalar operators are convenience APIs; generic engine code uses
  borrow-based trait methods.
- Public rendering is deliberate. Canonical `Display` forms are part of the
  surface and exact-string tests pin them, so an intended format change moves
  its tests with it.
- Public types grow by minor releases. Error enums, open catalogue and
  evidence enums, and output-only report structs are `#[non_exhaustive]`.
  Closed mathematical sets (outcomes, ADE kinds, places, `Plus`/`Minus`
  types), value types, inputs, budgets, and certificates that an external
  checker must be able to construct stay exhaustive.
- Diffs stay focused, with tests on the causal surface they change.
  Unrelated changes in the tree are usually someone's work in progress.

## Verification

Minimum core Rust gate:

```sh
cargo fmt -p ogdoad --check
cargo test -p ogdoad
cargo clippy -p ogdoad --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -p ogdoad
```

Additional gates:

- after changing the optional `grundy/` ruleset language:

  ```sh
  cargo fmt -p grundy --check
  cargo test -p grundy
  cargo clippy -p grundy --all-targets -- -D warnings
  RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -p grundy
  ```

- after changing Lean or a load-bearing proof claim:

  ```sh
  (cd formal && lake build --wfail)
  ```

- after changing a paper or bibliography:

  ```sh
  npm ci
  python scripts/check_writeups.py
  ```

The Clifford product tests `associativity_*` and
`general_product_reproduces_reduce_word_when_a_empty` are its core independent
oracles. The Weyl product independently compares its optimized standard path to
the general PBW normalizer. A new operation earns trust once a focused test
covers it.

## Documentation contract

- `README.md`: public description, supported surface, sharp non-claims.
- `docs/README.md`: the index of everything below.
- `docs/OPEN.md`: only unresolved mathematical statements and their best
  current reductions.
- `docs/ROADMAP.md`: unfinished engineering, new-feature work, and research
  directions not yet sharp enough for `OPEN.md`.
- `docs/VERIFY.md`: evidence classes, generated data, experiments, and build
  commands.
- `writeups/*.tex` + matching `.bib`: self-contained mathematical papers,
  compilable as PDF and convertible by Pandoc to standalone KaTeX HTML.
- `formal/README.md`: theorem map and proof/non-proof boundary.
- `grundy/docs/`: the language's normative spec, runtime contract, and stance.
- `CONTRIBUTING.md`, `SECURITY.md`: contributor process and threat model.
- Root and pillar `AGENTS.md`: orientation for agents, not public
  documentation.

Live docs carry no completion ledgers, dated audit diaries, retired
mechanisms, or provenance narratives; where history matters, a stable source
or Git history holds it.
