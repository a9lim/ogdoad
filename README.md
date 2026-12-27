# ogdoad

[![CI](https://github.com/a9lim/ogdoad/actions/workflows/ci.yml/badge.svg)](https://github.com/a9lim/ogdoad/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/ogdoad)](https://crates.io/crates/ogdoad)
[![docs.rs](https://img.shields.io/docsrs/ogdoad)](https://docs.rs/ogdoad)
[![License: AGPL v3](https://img.shields.io/badge/License-AGPL_v3-blue.svg)](https://www.gnu.org/licenses/agpl-3.0)

Ogdoad is a pure-Rust library for Clifford and Weyl algebras, quadratic forms,
and combinatorial games over exact, finite, local, and transfinite coefficient
systems. It has no dependencies.

Metrics may be degenerate, and characteristic two is first-class: the
quadratic and polar data stay independent,

```text
e_i^2             = q_i
e_i e_j + e_j e_i = b_ij
```

and an optional upper-triangular `a_ij` records the ordered contraction of a
general bilinear metric. Generic product code takes signs from `Scalar::neg`
and never branches on the characteristic.

## Scope and non-claims

A Clifford scalar is a commutative ring. Partizan games form only an abelian
group under disjunctive sum, so Ogdoad is not a Clifford algebra over all
games. Field-like game subclasses, such as finite nimbers and represented
surcomplex numbers, live in the scalar pillar; genuinely game-theoretic
constructions live in the games pillar.

Representation limits are part of the API:

- `Nimber(u128)` is `F_(2^128)`, not the algebraic closure of `F_2`.
- `Surreal` stores finite-support Conway-normal-form expressions, not
  arbitrary surreal series.
- Valued and local models have explicit precision caps and claim exact field
  laws only inside them.
- `Ordinal::nim_mul`, `nim_pow`, `checked_inv`, and `checked_sqrt` return
  `None` when a computation would need a Kummer row beyond the supported table
  or leave the represented segment; the `Scalar` multiplication wrapper panics
  if that boundary is ignored.
- Weyl algebras are infinite-dimensional with finite-support elements. In
  positive characteristic their enlarged centre is kept explicit, so the
  polynomial differential action is not claimed faithful.
- `Integer` and `Rational` panic on `i128` overflow rather than wrapping;
  `Rational::checked_add` and `checked_mul` return `None` instead.
- Fixed-width algebraic values and group orders use `u128` or `i128`;
  `usize` is for dimensions, indices, in-memory counts, and ABI hooks.

## Architecture

| path | role |
| --- | --- |
| `src/scalar/` | coefficient traits and exact, finite, valued, global, surreal, and ordinal backends |
| `src/clifford/` | metrics, blades, multivectors, products, versors, spinors, and geometric-algebra constructions |
| `src/weyl/` | alternating commutator forms, budgeted PBW products, Darboux coordinates, canonical transformations, symbols, centres, finite central fibres, and `p`-symbols |
| `src/forms/` | quadratic-form classification, characteristic-two Arf/Brown/Dickson theory, Clifford centers, Witt/Brauer and low Milnor symbols, Springer and local--global arithmetic, Hermitian and symplectic forms |
| `src/forms/integral/` | lattices, discriminant forms, codes, theta series, genera, neighbors, and Weyl-group reflections as Pin versors |
| `src/games/` | impartial, partizan, misère, loopy, thermographic, Witt--FIFO/Brown, octal-certificate, Hackenbush, and game-exterior constructions |
| `src/linalg/` | crate-private shared linear algebra |
| `grundy/` | unpublished typed ruleset language built on the public API |
| `formal/` | separately pinned Lean 4 development |
| `writeups/` | mathematical papers and BibTeX sources |

Public pillars re-export their children shallowly. Each source pillar carries
an `AGENTS.md` with its module map and local invariants, and
[`docs/README.md`](docs/README.md) indexes the project documentation.

The Weyl pillar builds `T(V)/(z_i z_j - z_j z_i - omega_ij)` from an
alternating scalar-valued form. `WeylAlgebra::standard(n)` orders generators
`x_0,...,x_(n-1),d_0,...,d_(n-1)` with `[d_i,x_j] = delta_ij`. Every
expanding operation has a variant with explicit term and work budgets, and
finite fibres require explicit size caps.
Over exact fields it certifies Darboux coordinates; in characteristic `p` it
certifies the centre, reduces to bounded central fibres, identifies
characteristic-two fibres with Clifford algebras, and gives executable
`p`-symbol presentations whose Brauer interpretation remains cited.

`grundy/` is a typed language for combinatorial games over Ogdoad: positions
are data, moves are functions, and every answer states its scope — exact,
a verified claim, or a sampled `Bounded` value. It is a workspace member with
`publish = false`; see [`grundy/docs/`](grundy/docs/README.md).

## Use

As a dependency:

```sh
cargo add ogdoad
```

The [API documentation](https://docs.rs/ogdoad) opens each pillar with
runnable examples, including the headline constructions of the papers below.
From a checkout, the examples tour the library and its research
instruments:

```sh
cargo run --example tour        # verified core
cargo run --example weyl        # Weyl algebras, centres, p-symbols
cargo run --example tropical    # thermography as tropical arithmetic
cargo run --example gold_form   # Gold forms from coin-turning games
cargo run --release --example norton_descent
cargo run --release --example octal_hunt
```

`bent_route`, `interactive_kernel`, `loopy_quadric`, and `misere_quotient`
are further bounded experiments.

A taste of the API:

```rust
use ogdoad::clifford::{CliffordAlgebra, Metric};
use ogdoad::forms::FiniteHermitianForm;
use ogdoad::games::{BrownSelector, GuySmithCertificate, OctalCode, WittFifoArena};
use ogdoad::scalar::{Fpn, Nimber, Scalar, Surreal};
use ogdoad::weyl::{WeylAlgebra, WeylRepresentationBudget};

// q and b are independent in characteristic two.
let metric = Metric::new(vec![Nimber(2), Nimber(3)], [((0, 1), Nimber(1))]);
let cl = CliffordAlgebra::new(2, metric);
let (e0, e1) = (cl.e(0), cl.e(1));
let anticommutator = cl.add(&cl.mul(&e0, &e1), &cl.mul(&e1, &e0));
assert_eq!(anticommutator, cl.scalar(Nimber(1)));

// Exact finite-support surreal monomials: (e0 e1)^2 = -(ω · ε) = -1.
let cl = CliffordAlgebra::new(2, Metric::diagonal(vec![Surreal::omega(), Surreal::epsilon()]));
let plane = cl.mul(&cl.e(0), &cl.e(1));
assert_eq!(cl.mul(&plane, &plane), cl.scalar(Surreal::from_int(-1)));

// Weyl algebras: [d, x] = 1, and the p-symbol residue of a central fibre.
let weyl = WeylAlgebra::<Nimber>::standard(1);
let (x, d) = (weyl.x(0), weyl.d(0));
assert_eq!(weyl.commutator(&d, &x), weyl.one());
let budget = WeylRepresentationBudget::new(4, 0, 0);
let psymbol = weyl.psymbol_presentation(vec![Nimber(2), Nimber(3)], budget).unwrap();
let xd = psymbol.fiber().reduce(&weyl.mul(&x, &d)).unwrap();
assert_eq!(psymbol.p_residue(&xd), Ok(Nimber(1)));

// A Hermitian form restricts to q(v) = h(v, v) over the fixed field.
type F9 = Fpn<3, 2>;
let hermitian = FiniteHermitianForm::diagonal(vec![F9::one(), F9::one()]).unwrap();
assert_eq!(hermitian.restrict_scalars().unwrap().dim(), 4);

// Games that compute a quadratic form and a Z/4-valued refinement.
let arena = WittFifoArena::try_new(&[true], &[0], 1).unwrap();
assert!(arena.quadratic_value());
let selector = BrownSelector::try_new(&[3], &[0], 1).unwrap();
let outcome = selector.outcome_class(100_000).unwrap();
assert_eq!(BrownSelector::decode_outcome(outcome), Some(selector.residue()));

// A checked period evaluates heaps of any size.
let code = OctalCode::try_new(&[2]).unwrap();
let certificate = GuySmithCertificate::compute(code, 1, 2, 16).unwrap();
assert_eq!(certificate.heap_grundy(10u128.pow(30)), 1);
```

## Mathematical status

The papers under `writeups/` form one research suite:

| paper | result |
| --- | --- |
| `transfinite_arf.tex` | classification over perfect Artin--Schreier-surjective characteristic-two fields and its full-nimber specialization |
| `goldarf.tex` | quadratic-refinement realization in normal play, Gold specialization, Brown selector, and game-exterior obstruction |
| `witt_realization.tex` | quadratic Witt coordinates over `F_2(t)`, finite impartial realization, explicit ramified naturality, and finite-static and singular no-go theorems |
| `thermo_newton.tex` | thermic regrading under Norton multiplication and its separation from Newton tropicalization |
| `semiring_stability.tex` | stable quadratic-pair classification over Hessenberg and supertropical semirings, the universal scalar-extension quotient, and the thermograph wall obstruction |
| `nim_fast_multiplication.tex` | quasi-linear canonical-word nim multiplication via explicit affine transforms to a primitive Artin--Schreier tower |
| `linking_affine.tex` | exact affine reductions and the remaining causal step for isolated-dummy FIFO linking |
| `excess.tex` | disproof of the piecewise nim-excess `0/1/4` rule, an infinite counterexample family, and remaining boundedness and selected-order questions |
| `misere_natural_realization.tex` | exact octal traces and periodic code compression, split and subtraction classifications, and exact misère Grundy quotients through heap 18 |

The last three papers carry the live open problems; their statements and
sharp proof boundaries are in [`docs/OPEN.md`](docs/OPEN.md). Lean checks
named algebraic components and end-to-end finite constructions, including the
literal Gold--Arf root; cited bridges and the open propositions stay outside
that boundary. See [`formal/README.md`](formal/README.md) for the theorem map.

## Verification

The default gate covers the published core:

```sh
cargo fmt -p ogdoad --check
cargo test -p ogdoad
cargo clippy -p ogdoad --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -p ogdoad
```

`grundy/`, the Lean development, and the papers have opt-in gates in [`docs/VERIFY.md`](docs/VERIFY.md). Contributions label each
mathematical claim as standard/cited, implemented and tested, proved here, or
open; see [`CONTRIBUTING.md`](CONTRIBUTING.md).

Ogdoad is licensed under AGPL-3.0-or-later.
