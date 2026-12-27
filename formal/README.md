# Lean formalization

`formal/` is a standalone Lean 4 project pinned to Lean and Mathlib `v4.32.2`.
`Ogdoad.lean` is the umbrella import.

```sh
cd formal
lake build --wfail
```

The development contains no `sorry`, `admit`, or custom `axiom`. Ordinary
theorems may report Lean's standard logical dependencies (`propext`,
`Classical.choice`, `Quot.sound`). `Excess.lean` and five FIFO route-limit
modules (`FifoPublicSeparatorAutomaton`, `FifoCommonDummyEventBoundary`,
`FifoPublicPrefixQueueCutBoundary`, `FifoTreeTrace`,
`FifoPairZeroMomentSafety`) also prove named finite propositions with
`native_decide`; for those declarations `#print axioms` adds Lean's generated
`<decl>._native.native_decide.ax_1_1`. They are exact replayable evaluator
results, not ordinary kernel reductions. No Misère module uses native
evaluation.

Lean checks only the declarations in this project. Rust implementations,
finite computations, source-backed data, cited theorems, and paper-level
compositions are separate evidence unless a theorem below connects them. A
`Prop`-valued definition — whether named `...Target`, `...Theorem`, or used as
the hypothesis of a conditional reduction — is not a proof; check whether a
theorem discharges it.

## Module architecture

Each formal theorem has one owning module, and paper entry points are
thin import-only manifests. (A few small private helpers, and the
`TwoDivisible` predicate in `GameExterior` and `BrownGame`, are duplicated.)

| layer | modules | contract |
| --- | --- | --- |
| shared algebra | `Algebra.ZModTwo`, `Algebra.ArtinSchreier` | paper-independent binary-scalar facts and Artin--Schreier tower algebra; neither imports a FIFO, Gold, Witt, excess, or nim module |
| certificate support | `Certificate.BinaryPolynomial` | one executable bit-polynomial multiplication, powering, remainder, and gcd evaluator; each consumer owns its modulus, constants, and claim |
| reusable components | `Quadratic.CharTwo` (bundling `Off`, `SymplecticBasis`, `WittFrame`, `CharTwoClassification`), `FifoMatching`, and the theorem-bearing modules below | each theorem lives in the narrowest domain module that owns it; bundles and paper modules import rather than restate |
| open-frontier bundle | `FifoFrontier` | the complete arbitrary-graph FIFO surface used by the linking paper; solved consumers such as Gold--Arf import only `FifoMatching` |
| paper entry points | `Papers.TransfiniteArf`, `Papers.GoldArf`, `Papers.WittRealization`, `Papers.LinkingAffine`, `Papers.Excess`, `Papers.NimFastMultiplication`, `Papers.SemiringStability`, `Papers.MisereNaturalRealization` | import-only manifests for the eight papers with Lean content (`thermo_newton.tex` has none); the preferred focused build targets |
| project root | `Ogdoad` | imports the eight entry points, so the full build covers every tracked module |

Gold--Arf and transfinite Arf both import `Quadratic.CharTwo` and neither
imports the other. `Papers.GoldArf` and `Papers.NimFastMultiplication` both
import `Algebra.ArtinSchreier`, whose only current consumer inside a theorem is
`NimFastMultiplication`. The three binary-field certificates in `Excess` share
`Certificate.BinaryPolynomial`:
the degree-110 ordinary-23 certificate (Rabin conditions, `native_decide`),
the degree-81 cubic countermodel (Rabin conditions, kernel `decide`), and the
degree-32 Fermat countermodel (`native_decide`, no irreducibility check). The
Rabin conditions are evaluated numerically; no theorem links them to Mathlib's
`Irreducible`.

## Closed results

| area | modules | kernel-checked result and boundary |
| --- | --- | --- |
| shared characteristic-two algebra | `Algebra.ZModTwo`, `Algebra.ArtinSchreier` | The common `F2` coefficient type and binary scalar lemmas; Artin--Schreier additivity, companions, and tower lifting; the finite-field Artin--Schreier image/absolute-trace-kernel equality; and irreducibility of `X^2 + X + a` exactly at trace one. Both are paper-independent; the trace-kernel and irreducibility theorems are standalone results with no downstream consumer yet. |
| characteristic-two quadratic forms | `Off`, `SymplecticBasis`, `WittFrame`, `CharTwoClassification` | Frobenius and Artin--Schreier plane reductions, a recursive orthogonal symplectic decomposition, a deterministic adapted basis, explicit canonical-form isometries, and classification by ambient, polar-radical, and quadratic-radical dimensions. A set-sized algebraically closed field is the formal proxy for each finite piece of Conway's proper-class `On_2`. |
| game-valued obstructions and Brown selectors | `GameExterior`, `BrownGame`, `BrownSelectorPGame` | Root-divisibility forces the stated exterior/Clifford coefficients to vanish; Brown refinements split as `lift(ell) + 2Q`; one parametrized finite partizan tree realizes the four Brown outcome classes. Moews's structure theorem for short games is a cited external input, not a Lean axiom. |
| Gold sources and extensions | `GoldDiagonal`, `GoldExtraspecial`, `GoldExtraspecialTrace` | Gold-specific quadratic-tower trace reconstruction, the universal cocycle group, the trace/Frobenius Gold specialization, and the order-eight quaternion cell over the canonical `GF(4)`. Lean's abstract finite fields are not definitionally identified with the Rust nimber backend. |
| Gold--Arf arena | `FifoMatching`, `ImpartialRealizer`, `PhysicalDeferred`, `GoldMatchingAlgebra`, `GoldArena` | Both seats force zero on matching-plus-isolates boards; the pass-free compiler has exact tempo and charge semantics; literal and deferred ledgers are conjugate with strategy trees transported both ways. `GoldArena.gold_literal_root_isP_iff` is the end-to-end literal-root theorem for every finite binary quadratic refinement, public basis, and input. It does not use arbitrary-graph FIFO linking. |
| realization bounds and comparison surfaces | `GoldNoEvaluator`, `GoldBlockCompression`, `GoldForkPadding`, `GoldSemantics` | Transcript-span and observation-weight lower bounds, induced block refinements, an outcome-preserving fork-padding obstruction, and an independent payoff-to-normal-play compiler. These are auxiliary theorems, not alternate end-to-end arena constructions. |
| imperfect-field Witt realization | `WittRealizationExact`, `WittRealization`, `WittTransfer`, `WittRamification`, `WittRamifiedRestriction`, `WittSingularBoundary` | The concrete parity-zero presented coordinate space has a finite sparse trace-character compiler into literal `0/*` arenas, with equality of all outcomes equivalent to equality of presented classes. The development also checks the trace-dual Scharlau Arf calculation, finite unit-jet substitution and exact Artin--Schreier normalization, one-place and fixed-finite-family obstructions, and the quasilinear absorption isometry. The Milnor--Scharlau exact sequence, the Aravire--Jacob classification and local decomposition, their equivalence with the actual `W_q(F_2(t))`, and the local quadratic-form interpretation of ramified generators remain the cited bridge. |
| stable semiring quadratic pairs | `SemiringQuadratic` | `hessenbergPolynomial_regular_isometric_hyperbolic` is the end-to-end finite-polynomial Hessenberg proxy: from bijectivity of the actual companion adjoint it proves Gram invertibility, proves internally that every invertible `MvPolynomial (Fin d) Nat` matrix is a permutation matrix, constructs its fixed-point-free transposition decomposition, and returns even rank plus an actual linear isometry of quadratic pairs with canonical hyperbolic planes. The module also proves that finite basis coefficients determine the entire pair, exposes Mathlib's characteristic-not-two diagonalization, and gives an explicit additive equivalence from the exact cyclic/hyperbolic/parity presentation to `ZMod 2`. The ordinal CNF--polynomial identification, connected-graph stable quotient, concrete supertropical semiring and lift presentation, and thermograph facts remain cited or paper-level bridges. |
| canonical nim multiplication | `NimFastMultiplication` (with `Algebra.ArtinSchreier`) | Artin--Schreier additivity, then the nim-specific trace carry through a quadratic generator, three-variable-product quadratic split, affine Artin--Schreier generator shift, involutive two-block coordinate transform, preservation of the canonical tower equations under ring equivalence, and exact recovery of source-basis product coordinates. The concrete Conway tower, De Feo--Schost algorithms, and asymptotic bounds remain cited or paper-level inputs. |

## Arbitrary-graph FIFO linking

**Checked reduction.** `Fifo` defines the game, proves determinacy and the
stopped close-first theorem, and defines the proposition `FifoLinkingTheorem`.
The full graph-free equivalence is
`UniversalPublicPolicyAffine ↔ FifoLinkingTheorem`.
[Public-policy duality](Ogdoad/FifoPublicPolicyDuality.lean) · [Complete FIFO module list](Ogdoad/FifoFrontier.lean)

| Step | Checked result and source |
| --- | --- |
| Solved regimes | Either defender seat wins on a matching with isolates. A close-first attacker loses from the isolated-dummy root. [Matching strategy](Ogdoad/FifoMatching.lean) · [Close-first reduction](Ogdoad/FifoNormalization.lean) |
| Local identities | Queue cuts, live-star increments, complete reply fans and their prefix cancellations give exact relations inside a strategy. [Causal identities](Ogdoad/FifoCausal.lean) · [Fan identities](Ogdoad/FifoOuterFan.lean) |
| Separator minimum | A minimum on sheet one either selects a real open or occurs at a defender node with the dummy spent and closing blocked. In the selected branch the reply fan lies on sheet zero and the old queue carries odd debt. [Ancestry](Ogdoad/FifoPublicSeparatorAncestry.lean) · [Queue debt](Ogdoad/FifoPublicSeparatorQueueDebt.lean) |
| Strategy minimum | The same-root extraction retains the defender's whole fan. The incoming move is a charged close or an open from a ko-protected singleton. The attacker then closes a charged front. [Two-case extraction](Ogdoad/FifoStrategyBadAncestryClear.lean) |
| Limits on splicing | Local models show where projection to a state DAG, deleting the dummy or identifying the debt vertex with the last charging neighbor loses ancestry. Graph shears also have explicit hypotheses. [State DAG](Ogdoad/FifoPositionalStateDAGBoundary.lean) · [Dummy deletion](Ogdoad/FifoDummyDeletion.lean) · [Charged close](Ogdoad/FifoLastChargedCloseBoundary.lean) · [Shears](Ogdoad/FifoCongruenceOutcomeBoundary.lean) |

**Paper boundary.** The causal factor extension would select an odd family
of compatible continuations and earlier defender siblings. No theorem in
the manifest constructs that family for an arbitrary separated policy.
The Gold–Arf realization uses only the matching theorem.
[FIFO paper](../writeups/linking_affine.tex) · [Open problem](../docs/OPEN.md#1-isolated-dummy-fifo-linking)

## Finite excess in transfinite nim multiplication

**Checked components.** The synchronized-tower disproof uses ordinary Lean
proofs for its algebra and arithmetic. The table follows the dependencies
from the seeds through the disproof to the surviving order questions.
[Paper entry point](Ogdoad/Papers/Excess.lean)

| Step | What Lean checks |
| --- | --- |
| Literal seed inputs and degrees | `Excess.z36_expansions`, `z36_expansion_109`, `z36_minor_37` and `z36_minor_109` check the two tensor calculations. [Seed arithmetic](Ogdoad/ExcessSeed.lean) gives the binary orders of 37 and 109 and the synchronization congruences at levels `18t`. [Primitive row primes](Ogdoad/ExcessPrimitive.lean) gives a prime of order `36 * 37^a * 109^a` at every positive level. |
| Equal norms | The half-norm factorization, power transfer and `kummer_half_norm_synchronized` are conditional algebraic statements. Binomial translation rigidity separates two components fixed through their sum. [Equal norms](Ogdoad/ExcessEqualNorm.lean) · [Kummer degree](Ogdoad/ExcessKummerDegree.lean) |
| Translates | Cubic and quartic exponent separation and coefficient proportionality supply the algebra behind primitive support on nonzero translates. [Translate support](Ogdoad/ExcessTranslateSupport.lean) · [Quartic norm](Ogdoad/ExcessQuarticSupport.lean) |
| Excess gaps | Five-power eigencharacter identities, the cubic fifth-root product and character transfer, and the mixed Artin–Schreier action, orbit minima and first-failure transfer. The finite mixed orbits use kernel `decide`. [Five-power](Ogdoad/ExcessFiveGap.lean) · [Cubic](Ogdoad/ExcessCubicGap.lean) · [Mixed cubic](Ogdoad/ExcessMixedGap.lean) |
| Selected orders | Power and full-primary order criteria, defect bounds, ordinary mirror and degree lemmas, cubic power sums and torsion action, exceptional sparse norm and Cayley identities, Conway–Fermat packet and Fibonacci identities, and marked Frobenius holonomy. [Algebra and finite certificates](Ogdoad/Excess.lean) |
| Packing bounds | Top-coefficient cancellation and injectivity of normalized rational evaluations in the ordinary arm. Coprime circle/real splitting and the factor-of-three order bridge in the cubic arm. [Ordinary packing](Ogdoad/ExcessOrdinaryPacking.lean) · [Cubic packing](Ogdoad/ExcessCubicPacking.lean) |

**Paper boundary.** The disproof uses the tensor interpretation of the seed
minors and the literal Conway component recursion to specialize the algebra.
The paper proves the finite-field divisor and orbit arguments for the translate
and gap results. It also supplies the ancestry and counting arguments for the
packing estimates, literal bottom-polynomial nonreciprocity, the cubic
first-relation and exceptional norm-fibre analyses, and the elliptic-curve,
Prym and divisor-lattice arguments for the Fermat chain. No end-to-end Lean
declaration concludes the disproof. `SelectedLogUnitTarget`,
`ExceptionalColumnTarget` and its alias `DPrimeTarget` define propositions.
[Excess paper](../writeups/excess.tex) · [Open problems](../docs/OPEN.md#2-finite-excess-in-transfinite-nim-multiplication)

The random-model module has a different hypothesis. For independent events
indexed by odd primes with probabilities at least `c/p` for fixed `c > 0`,
almost surely infinitely many occur. With probabilities `1/p`, the expected
count on a finite set is its sum of reciprocals. Applying this model to
selected Conway elements would require a law for that sequence.
[Random-model theorems](Ogdoad/ExcessRandomModel.lean)

## Natural realization of finite misère quotients

**Checked components.** The modules in the misère entry point use ordinary
logical axioms. The transition table connects a heap rule to the quotient
claims in the paper.
[Paper entry point](Ogdoad/Papers/MisereNaturalRealization.lean)

| Step | What Lean checks |
| --- | --- |
| Table and code | Transition determinism by least rank, meximality and exclusion of self-options, exact quotient fibres, periodic records and their finite certificate. [Transition algebra](Ogdoad/MisereTransition.lean) · [Octal certificates](Ogdoad/MisereOctalCertificate.lean) |
| Periodic synthesis | Safe saturation with terminal parity, terminal-prefix repair and actual compressed masks of length at most `3N+2p`. `compressed_records_mem_saturation` accepts every compressed heap record. [Saturation](Ogdoad/MisereSaturation.lean) · [Terminal repair](Ogdoad/MisereOctalTerminal.lean) · [Compression](Ogdoad/MisereOctalCompression.lean) |
| Split codes and finite targets | The unary-language dictionary, free star involution and odd-removal parity trace. For a two-element target with a split, four candidates checked through heap `d+5` decide totality. A two-element ideal in a reduced valid quotient forces the entire star quotient. [Language equations](Ogdoad/MisereTraceLanguage.lean) · [Parity and binary criterion](Ogdoad/MisereParityTrace.lean) · [Ideal obstruction](Ogdoad/MisereIdealObstruction.lean) |
| Heap constructions | Typed prefix/pad/unary-tail realization and the inert-pad obstruction. Dilating a no-split code interleaves its original trace with subtraction traces when one table accepts both. [Normal form](Ogdoad/MisereNaturalUniversality.lean) · [Dilation](Ogdoad/MisereOctalDilation.lean) |
| Ordinary subtraction | Ferguson's shift and the outcome law on arbitrary finite heap lists. For finite positive subtraction sets, `finite_subtraction_eq_nim` also identifies a single heap with the Nim heap of its SG value against every ranked impartial context. [Subtraction law](Ogdoad/MisereSubtraction.lean) · [Context equivalence](Ogdoad/MisereSubtractionContext.lean) |
| Grundy's game | Finite coloring supplies unequal summands of the same color as their sum. A square option forces distinct consecutive positive powers. [Grundy obstruction](Ogdoad/MisereGrundyObstruction.lean) |

**Paper boundary.** The grammar hardness reduction, quotient interpretation
of compressed records, finite synthesis algorithm, explicit binary mask and
subtraction classifications, and transport to numbered heaps are paper
arguments. The prefix presentations, separating contexts and missing-mate
obstruction for Grundy's game also live in the paper. General finite-octal
synthesis and the full Grundy quotient remain open.
[Misère paper](../writeups/misere_natural_realization.tex) · [Open problems](../docs/OPEN.md#3-natural-realization-of-finite-misère-quotients)

## Review contract

- Put a reusable declaration in a paper-independent domain module; paper entry
  points stay import-only manifests.
- Keep each `Papers.*` entry point synchronized with its paper, and
  `Ogdoad.lean` synchronized with the complete set of entry points.
- Keep the project placeholder-free and `--wfail` clean. Nine modules disable
  specific linters with `set_option linter.* false`; do not widen that.
- Prefer transparent definitions and ordinary `decide` for finite proofs when
  practical; document any stronger evaluator.
- State cited inputs as theorem parameters or paper hypotheses, never as custom
  axioms.
- Update this map when a theorem boundary changes. A successful build proves
  only the declarations present, not an unencoded prose synthesis.
