# Selected excess rows and proof notes

The piecewise `0/1/4` rule fails on an infinite family of synchronized
Conway towers. The exact excesses on that family, the set of all possible
values and absolute boundedness remain open. This directory contains
computed rows, the programs that test them, and arguments about particular
families and probability models.
[Paper](../../writeups/excess.pdf) · [Open questions](../../docs/OPEN.md#2-finite-excess-in-transfinite-nim-multiplication)

## Computed rows

| Record | Distinct primes above 727 | Largest prime | Source |
| --- | ---: | ---: | --- |
| Peeters' calculator (CGSuite term algebra, C++ port, commit `9f7d67c`) | 896 | 12,281 | [Third-party snapshot](data/peeters_records.json) |
| Reference engine | 915 | 72,481 | [Local results](data/results_ref.jsonl) |
| Crossed-binomial engine, additional rows | 16 | 8,609 | [Local results](data/results_v2.jsonl) |

All 931 local values agree with the piecewise rule on these primes. Of
these, 379 also occur in Peeters' snapshot and agree there, leaving 552
additional rows. The reference engine reproduces the 111 OEIS rows within
its degree cutoff of 60,000. The crossed-binomial engine has a separate
515-row validation set. It recovers the selected norm at 359 up to conjugacy
and computes the row at 1433. The 126 OEIS rows through 709 and the dedicated
certificates at 359, 719 and 727 have separate provenance.
[Validation records](data/v2_validation_log.jsonl) · [Certificate formats](../certificates/README.md)

## Computing a row

1. Run `python3 census.py N` to enumerate residue degrees, component sets,
   predicted values and working degrees through prime bound `N`. Computing
   the predicted value is only the planning step.
2. The [reference engine](ref/) builds one sparse binary field, inserts
   components in dependency order and reuses shared ancestors. It checks
   the Artin–Schreier or radical equation and the degree at each extension,
   then applies the Euler power test. Sparse-modulus construction limits
   the feasible field degree.
3. The [crossed-binomial engine](v2/README.md) tests singleton tops,
   two-component ratio rows and rows with one odd and one finite component.
   It takes a norm before the Euler test. Inherited levels, larger parent
   fields and rows with three or more components are outside its crossed
   reduction. The driver uses the reference route where feasible.

Both C++ engines use NTL, gf2x and GMP. The reference driver is
`ref/search_ref.py`, its program emitter is `ref/rowprog.py`, and its
OEIS comparison is `ref/validate.py`. The [engine plan](notes/V3_PLAN.md)
specifies independent minimal-polynomial checks and the protocol for
certifying a hit. If ancestor values were supplied provisionally, locating
a failure at a particular prime requires checking those ancestors too.

## Proofs, models and further reductions

| Question | Argument and scope |
| --- | --- |
| Which translates have the same power status? | Frobenius, inversion and a fifth-root product tie whole sets of translates. The paper gives the literal ordinal gaps. In the mixed degree `4·3^k` family the finite tail starts at 4, so exhausting the nim translates below 16 excludes ordinal offsets 0 through 11 after a failed zero test. [Working argument](notes/overnight/B1-forcing.md) · [Review](notes/overnight/verify/B1-forcing-codex.md) |
| What does the residue symbol detect? | For the cubic and exceptional row primes, cyclotomic units relate failure to a class-group component or splitting over the selected prime above two. The relative field and prime matter. The exceptional norm has trivial primary projection at mixed row primes of degree `4·3^k`. [Cubic and exceptional unit calculation](notes/codex_theoremC_and_D.md) · [Two-component reduction and qualifications](notes/overnight/verify/B2-armZ-codex.md) |
| How large can the selected Fermat order be shown to be? | Pole-degree estimates on the supersingular curve give a quadratic lower bound in the degree. Passing to normal closures of the Artin–Schreier tower gives a superpolynomial lower bound. These research arguments still fall short of the full Fermat order. [Proof notes and reviews](notes/overnight/SUMMARY.md) |
| How many failures would a random model predict? | For independent, uniform coordinates, the failure probability at a row prime is `1/p`. The finite expected count is the sum of those reciprocals and infinitely many failures occur almost surely. Bounded excess in the proposed translate model needs additional independence across classes of translates. Only the deterministic tower answers the range question. [Model draft](notes/random_model_section_reviewed.tex) · [Lean model theorems](../../formal/Ogdoad/ExcessRandomModel.lean) |

The [engine specification](notes/SPEC.md), [design corrections](notes/codex_design.md)
and [prototypes](prototypes/) document how to reproduce and extend the search.
The proof and review notes retain their original hypotheses and tests. The
[research summary](notes/overnight/SUMMARY.md) identifies their qualifications.
