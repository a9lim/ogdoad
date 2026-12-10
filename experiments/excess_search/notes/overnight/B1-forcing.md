# B1 — forced translates and the structure of possible excess values

Avenue B1 of the overnight run. Tags: [S] standard/cited, [D] derived here
with proof, [N] checked by a named small computation, [H] heuristic.

The translate identities below give excess gaps. The Euler-factor argument tests rational character support. A nonzero rational component still needs an integral reduction and a residue test at the selected prime. [Review](verify/B1-forcing-codex.md) · [Summary](SUMMARY.md)

## 1. The CM forcing lemma, checked and generalized

### 1.0 Conventions [D]

Fix an odd prime `p`, `h = ord_p(2)`, and `x` in `F_{2^E}^x` with `h | E`.
Every field degree in Conway's tower below `alpha_p` has only prime factors
`< p`, so `p` does not divide `E/h` and `v_p(2^E-1) = v_p(2^h-1) =: e_p`.
Hence `x` is a `p`-th power in its defining field iff `p^{e_p}` does not
divide `ord(x)`. Write `Phi_p(x) in Z/p` for the Kummer character
(`x^{(2^E-1)/p} = theta^{Phi_p(x)}` for a fixed primitive `p`-th root `theta`).
`Phi_p` is a homomorphism with `Phi_p(Frob^j x) = 2^j Phi_p(x)`, and it kills
every element whose order is prime to `p`. A translate `c` is **forced at
level h** if `Phi_p(kappa + c) = 0` for every row prime `p` of level `h`
(that is, `ord_p(2) = h`).

### 1.1 The coordinator's lemma: correct, with one hypothesis made explicit [D]

The proof is right. It needs `P^+ = P cap M^+` to be **inert**, not
ramified, in `M/M^+`. "`c` lies in the decomposition group" alone is not
enough: if `P^+` ramifies, `c` acts trivially on `O/P` and the step
`red(c u) = red(u)^{2^{E/2}}` fails. For `M = Q(zeta_N)` with `N` odd, 2 is
unramified, so the cyclotomic uses in the digest are fine. Kronecker is
applied correctly: for CM `M`, `tau o c = conj o tau` for every embedding,
so `|tau(u/cu)| = 1`.

**Finite-field core (no number field needed) [D].** If `x^{2^g - 1} = rho`
with `ord(rho) = w`, then `ord(x) | w (2^g - 1)`. So `x` is a `p`-th power for
every `p` with `p ∤ w` and `h ∤ g`. The CM lemma is the case
`g = E/2`, `rho = red(u/cu)^{-1}`. Its finite content in the cyclotomic case
is the identity `(1+t)^{2^{E/2}} = 1 + t^{-1} = t^{-1}(1+t)` whenever
`2^{E/2} ≡ -1 (mod ord t)`. (Lean: `lean/B1Forcing.lean`, `twist_forcing`.)

**Subfield form [D].** More generally: if `u^n = zeta v` with `zeta` a root of
unity of order `w`, and `v` a `P`-unit of a subfield `L ⊂ M`, then
`ord(red u) | n w (2^{f(P cap L)} - 1)`. CM is the case `L = M^+`, `n = 2`,
`v = u c(u)`, and it bites only when `P^+` is inert, where
`f(P^+) = E/2`.

### 1.2 Norms when E/h is even: CM carries no information [D]

If `h | E/2`, the constraint `x^{2^{E/2}-1} in mu_w` defines the set
`mu_{w(2^{E/2}-1)}`, and this set contains the whole `p`-Sylow subgroup
`mu_{p^{e_p}} ⊂ F_{2^h}^x ⊂ F_{2^{E/2}}^x`. So the CM constraint says nothing
about `Phi_p(x)`, and hence nothing about the norm to `F_{2^h}` (on
`p`-primary parts, the norm is an isomorphism). Any information there has to
come from somewhere else. The next subsection gives one such source.

### 1.3 The general criterion: Euler-factor forcing (strictly extends CM) [D] using [S]

Every translate `kappa + c` with `kappa, c` nonzero is `c (1 + t)`, where
`t = kappa/c` is a root of unity of odd order `N`. Lift it to the cyclotomic
unit `1 + zeta_N` in `M = Q(zeta_N)`; `1 + zeta_N` is a unit for odd
`N > 1`. Let `G = (Z/N)^x` and `D = <2> ⊂ G` (so `|D| = E`). Call a Dirichlet
character `psi` mod `N` **relevant at level h** if it is even and `psi(2)` has
exact order `h`.

**Theorem A (Euler-factor criterion, with the reduction hypotheses).**
Let $p$ be a row prime with $p$ coprime to $N\varphi(N)$. Fix compatible
roots of unity, a prime over 2 for reduction, and a prime over $p$ in the
character coefficient ring. In additive notation modulo torsion, a
nontrivial even character $\psi$ of conductor $f$ satisfies

$$
e_\psi[1+\zeta_N]=
\frac{\psi(2)-1}{[\mathbf Q(\zeta_N):\mathbf Q(\zeta_f)]}
\prod_{\ell\mid N,\ \ell\nmid f}(1-\psi_f(\ell)^{-1})
\,e_\psi[1-\zeta_f].
$$

Indeed $1+\zeta_N=\sigma_2(1-\zeta_N)/(1-\zeta_N)$. Apply the
cyclotomic norm relation and project to the character component. The norm
on the inflated component multiplies by the displayed extension degree.
For prime-power $f$ the element before projection is an $S$-unit. The
nontrivial component has zero valuation at the unique ramified prime, so
its projection lies in the unit component. [Normalization and example](verify/B1-forcing-codex.md)

The Kummer map after reduction satisfies $\Phi(\sigma_2 v)=2\Phi(v)$.
Only characters with $\psi(2)\equiv2$ at the fixed coefficient prime can
contribute. If their Euler factors all vanish, $\Phi_p(1+t)=0$. Extending
this conclusion to $\kappa+c=c(1+t)$ requires $\Phi_p(c)=0$. A surviving
rational projection can still be divisible by $p$ in the unit lattice or
vanish on reduction. For prime-power $N$ the Euler product is empty.
All relevant rational projections vanish precisely in the CM case
$-1\in D$ and $h\nmid E/2$: even characters kill complex conjugation,
and when $-1\notin D$ every character of $D$ extends to an even character.

**Example: Euler forcing beyond CM [D] (check in §1.4).**
`N = 3*61 = 183`, `E = ord_183(2) = 60`, `h = 3`, `p = 7`. Here `-1 ∉ D`
(`-1` is `2^1 mod 3` but `2^{30} mod 61`), so CM does not apply, and
`E/h = 20` is even. Every relevant `psi` has `psi_3 = 1`: a nontrivial `psi_3`
would force `psi_61` odd, giving `psi(2)` 2-part of order 4. Also
`psi(3) = psi_61(2)^6 = 1`, because `3 ≡ 2^6 (mod 61)` and `3 | 6`. So
`1 + t` is a 7th power for every `t` of order 183 in `F_{2^60}`. Elementary
form: `prod_{s in mu_3}(1 + ts) = 1 + t^3`. Then
`Phi(1+t^3) = 2^6 Phi(1+t_61) ≡ Phi(1+t_61)`, and the conjugate `t^{-2^{30}}`
gives `(1 + 2^{30}) Phi(1+t) = 2 Phi(1+t) = 0 (mod 7)`.

### 1.4 Sanity computations [N]

The scripts are scratch files, not part of the repo: `gf.py` and `checks.py`
do `GF(2^n)` arithmetic with a polynomial basis; `classes.py` and
`classes257.py` implement the Theorem A coefficient engine of §3. Each run
takes under 15 s.

- **Arm C, k = 1** (`F_{2^12}`, `p = 7`): `Phi(zeta+1) = 3` and
  `Phi(zeta+s) = 4 = -3` for all four `s in mu_5 \ {1}`, matching the
  prediction `-Phi(zeta+1)` of §3.1. All twelve `c in F_16 \ F_4` give
  non-7th powers.
- **Arm C, k = 2** (`F_{2^36}`, `p = 73`): `Phi(zeta+s) = 3 = 26 Phi(zeta+1)`
  for all four `s`. Here `26 = (2^5-1)/4 mod 73`, since `5 ≡ 2^5 (mod 27)`.
  **Arm D, k = 2** (`F_{2^36}`, `p = 19`): the `F_4` translates give
  `Phi = 0`, and all twelve `F_16 \ F_4` translates are non-19th powers.
- **Arm O, r = 5, a = 1** (`F_{2^20}`): at `p = 31` and `p = 11`,
  `Phi(1+omega xi) = Phi(1+omega^2 xi) = ((2^7-1)/2) Phi(1+xi)`, as
  predicted. At `p = 41` (top level), `Phi(1+xi) = 0` (CM-forced) and
  `Phi(1+omega xi) + Phi(1+omega^2 xi) = 0`.
- **Euler forcing at N = 183** (`F_{2^60}`, `p = 7`): `Phi_7(1+t^a) = 0` for
  all 120 primitive `t^a`. Control: for `u` of order 61,
  `Phi_7(1+u) = 6 ≠ 0`.
- **Lean** (`lean/B1Forcing.lean`, checks clean): `twist_forcing` (any
  monoid), `twist_forcing_field`, `dist3`
  (`(1+t)(1+t omega)(1+t omega^2) = 1+t^3`), and `kummer_lin_zero_iff` (the
  linear step used in §3.1/§4).

## 2. Frobenius / twist ties

**Lemma T1 (affine twist tie) [D].** Let `sigma = Frob^j` and suppose
`sigma(kappa) = zeta kappa + d`, where `zeta` has order prime to `Pi_h` and
`d` is a finite nimber. Then `kappa + c` and
`kappa + zeta^{-1}(sigma(c) + d)` have the same `p`-power status for every
row prime `p` of level `h`. In fact
`Phi_p(kappa + zeta^{-1}(sigma c + d)) = 2^j Phi_p(kappa + c)`.

*Proof.* `sigma(kappa + c) = zeta (kappa + zeta^{-1}(sigma c + d))`, and
`Phi_p(zeta) = 0`. ∎

The lemma includes the Artin–Schreier ties of the Fermat components
(`Frob^j c_n = c_n + sum_{i<j} pi_n^{2^i}`, where `pi_n = c_0...c_{n-1}`).
For example, in arm Z with `Q = {3^b, 2^a}`, `Frob^{2^{a-1}}` (suitably
lifted) fixes `zeta_b` and sends `c_{a-1}` to `c_{a-1}+1`, so `kappa + 1` is
tied to `kappa`.

**Lemma T2 (tie classes) [D].** Forcedness is constant on tie-connected sets.
A chain to a translate of known power status determines that status
at its other endpoint. A fixed point of a twist with `h ∤ j` is forced
by `(kappa+c)^(2^j-1) = zeta` and §1.1.

For a common order `N = ord(t_c)`, Frobenius and inversion carry
`t_c` through its `±D`-orbit. With prime-to-`p` prefactors these
operations preserve power status. Distribution relations such as
`prod_(s in mu_l)(1+ts) = 1+t^l` can also link distinct orders, as
in arm C. Section 4 explains which of the resulting linear relations
give exclusions after reduction at a row prime.

## 3. Per-arm forced and tied translates

For each translate `c`, the engine (`classes.py`) builds the Theorem A vector
`v_c[psi] = [f_psi | N_c] * psibar(u_c) * prod_{l | N_c, l ∤ f_psi}(1 - psi(l))`
over the relevant `psi` mod `L` (one prime `P | p`, i.e. `psi(2) = e^{2 pi i/h}`),
where `t_c = zeta_{N_c}^{u_c}` in a compatible system. The vector is zero
exactly when `c` is forced. Proportional vectors mean the same status at every
row; that covers ties and the explicit relations below. The `c < 16` columns
are proved for all parameters [D]. The `< 256` lists are [N] at the stated
smallest instance and hold for generic `p` (all `p` outside the finite set
where a char-0 linear relation has `P` in a denominator).

| arm (instance) | level `h` | forced `c<16` | classes among `c<16` (same status) | new directions `c<256` [N] |
|---|---|---|---|---|
| C (all k; ran k=1,2) | `3^k` | {0} | {1,...,15}: one class | 1,16,18,24,26,64,65,67 |
| D (all k; ran k=2) | `2*3^k` | {0,1,2,3} | {4,...,15} | 4,16,18,24,26,64,65,67 |
| O r=5 (all a; ran a=1) | `5^a`, `2*5^a` | {0} | {1,...,15} | 1,16,18,20,24,26,28,33 |
| O r=5 | `4*5^a` | {0} ∪ `eps*mu_5` = {0,2,6,7,12,15} (a odd) | the other 10 | 1,16,18,20,24,26,28,30 |
| O r=17 (a=1) | 17, 34, 68 | {0} | [1,14],[2,9],[3,7],[4,6],[5,15],[8,13],[10],[11,12] | 1,2,3,4,5,8 (rank 6 of 8) |
| O r=17 (a=1) | 136 | {0,10} | the same minus [10] | 1,2,3,4,5,8,11 |
| O r=257 (a=1) | `257*2^s`, s=0..4 | {0} | 15 singletons | all of 1..15 new (rank 126–127 of 1024) |
| Z `Q={3^b,4}` (all b; ran b=1) | `4*3^b` | {4,5,6,7} | {0,1,2,3,8,...,15} | 0,16,18,24,26,64,65,67 |

Here `eps` is the `mu_3`-part of `kappa_{5^a}`: it is `2` for odd `a` and `3`
for even `a` [D], since `(kappa_{5^{a+1}})_3 = (kappa_{5^a})_3^2` because
`5^{-1} ≡ 2 (mod 3)`. The engine confirms `eps = 2` at `a = 1`. For `r = 17`
the 289-class is `c = eta = 10`, the `mu_5`-part of `kappa_17` [N].

### 3.1 Proofs of the `c < 16` columns [D]

- **Arm D** (as in Codex, confirmed). `c in F_4`: `kappa + c` is a root of
  unity times `1+t` with `ord t = 3^{k+1}` and `-1 in D`, `E = h`, so it is
  CM-forced. `c in F_16 \ F_4`: `t = zeta/c` is primitive of order
  `N = 5*3^{k+1}` and `G = ±D`, so all twelve are tied. The relevant `psi`
  is `lambda_5 psi_3` of full conductor.
- **Arm C.** `{1,2,3}` are tied, since `2` is a primitive root mod `3^{k+1}`.
  For the twelve `c in F_16 \ F_4`: apply `dist3` with `mu_5`, i.e.
  `prod_{s in mu_5}(zeta+s) = zeta^5+1 = Frob^j(zeta+1)` with
  `5 ≡ 2^j (mod 3^{k+1})`. The four `zeta+s`, `s ≠ 1`, are tied with ratio
  `2^j'`, where `j' ≡ 0 (mod 3^k)`. They have equal `Phi` because every
  relevant `psi` is trivial at 5. Therefore
  `Phi(zeta+s) = ((2^j-1)/4) Phi(zeta+1)`. Since `5 ≡ 2^5 (mod 9)` we get
  `j ≡ 5 (mod 6)`, so `3^k ∤ j` and `2^j ≢ 1 (mod p)`. With
  `kummer_lin_zero_iff`, all fifteen nonzero `c < 16` have the status of
  `kappa+1`. The other `c in F_16\F_4` are `omega^i s`, tied to these. This
  strengthens Codex §7, which needed both classes to fail separately.
- **Arm O, r = 5.** Class I: `c` with `c_3 ≠ eps`, so `N = 3*5^{a+1}`.
  Class II: `c in eps*mu_5`, so `N = 5^{a+1}`. Each class is one `±D`-orbit
  (`G = ±D` for both). Apply `dist3` to `t = kappa`:
  `(1+eps xi)(1+eps^2 xi)(1+xi) = 1+xi^3`, where `3 ≡ 2^{j'} (mod 5^{a+1})`
  with `j'` odd. Also `1+eps^2 xi` is tied to `1+eps xi` with ratio
  `2^{2*5^a}`. At `h = 4*5^a` that ratio is `-1`, consistent with class II
  being CM-forced. At `h in {5^a, 2*5^a}` the ratio is `+1`, so
  `2 Phi(I) = (2^{j'}-1) Phi(II)`. Here `2^{j'} ≢ 1`, because `h | j'` would
  need `j'` even (`h = 2*5^a`) or `3^4 ≡ 1 (mod 5^{a+1})` (`h = 5^a`), and
  both fail. So I and II have the same status at the two lower levels.
- **Arm Z, `Q = {3^b, 4}`** (`kappa = zeta_b + 4`, `E = h = 4*3^b`). For
  `c in {4,5,6,7}`, `kappa + c = zeta_b + (c xor 4)` lies in
  `F_{2^{2*3^b}}`, which has no `p`-part, so these are trivially forced.
  Otherwise `y = c xor 4 in F_16 \ F_4`, `t = zeta_b/y` has order
  `5*3^{b+1}`, and `G = ±D`, so all twelve are tied to `c = 0`.
  Concretely, `Frob^{2*3^b}` takes `4 -> 5`, and `y -> rho y^{-2^j}` gives
  the inverse ties.

## 4. First nonpower translates and ordinal offsets

### 4.0 Possible-values principle [D]

Fix a level and a prime `P | p`. By Theorem A,
`Phi_p(kappa+c) = <v_c, X(p)>`, where `X(p)` is the vector of unknown Kummer
coordinates `Phi~_P(e_psi(1-zeta_{f_psi}))`, one per relevant `psi`. Suppose
`v_c = sum_{c'<c} a_{c'} v_{c'}` with `P`-integral coefficients `a_{c'}`.
Then "all `c' < c` are `p`-th powers" implies "`c` is a `p`-th power". Hence
the first successful nim index lies in `S_X = {c : v_c not in span(v_{c'} : c' < c)}`. This index equals the ordinal excess for a zero finite tail. For ties and for the
explicit relations of §3.1 the coefficients are `±2^j`, `(2^j-1)/4` and
`(2^j-1)/2`, all `p`-units, so the statements below that use only those
relations hold for **every** row prime.

### 4.1 Arm D: the parked value m_p = 6 is wrong; Codex is right [D]

The parked notes partitioned `F_16 \ F_4` into orbits under a proper
subgroup of the tie group. Two ingredients were missing: the inversion tie
`1 + t^{-1} = t^{-1}(1+t)`, and the observation that `G = ±D` for
`N = 5*3^{k+1}`. With both, all twelve translates form a single class, as in
Codex §7. So `m_p ≠ 4` implies `m_p ≥ 16`. At 16 there is a new rational character direction: `kappa + 16 = 16(1 + zeta/16)` with `ord(zeta/16) = 85*3^{k+1}`.
The relevant character with `psi_5 = lambda_5`, `psi_17 = lambda_17` (the
Legendre symbol mod 17, trivial on `<2>` and even) and `psi_3` of 2-part `+1`
and 3-part of order `3^k` has full support, so it gives a coordinate
independent of the 4-class.

### 4.2 Theorems [D] (all parameters, all row primes)

- **Arm C:** `m_p in {1} ∪ [16, ∞)`. This is new: the 4-class is tied to the
  1-class (§3.1).
- **Arm D:** `m_p in {4} ∪ [16, ∞)`.
- **Arm O, r = 5 (all a, all three levels):** `m_p in {1} ∪ [16, ∞)`.
- **Arm Z, `Q(h) = {3^b, 4}`, `h = 4*3^b`.** The finite tail starts at 4. The tied nim translates exhaust ordinal offsets 0 through 11, so `m_p in {0} ∪ [12, ∞)`.

In all four cases a failing row has every translate below 16 a `p`-th power.
The next rational direction is at nim index 16. In arm C the full-support
character at `c = 16` is `x_5 = x_17 = i`, `(x_3)_2 = -1`.

### 4.3 Sharper lists below 256 [N] (smallest instance, generic p)

The small-instance calculation has eight character columns. The following
indices add rational directions up to 255. To exclude a value at a row
prime one still needs exact dependence certificates with denominators
invertible at that prime.

- C (k = 1, 2), D (k = 2), Z `{3,4}` (b = 1):
  possible pivot indices `{pred} ∪ {16,18,24,26,64,65,67} ∪ [256, ∞)` in nim-translate order.
- O r=5 (a = 1): `{1} ∪ {16,18,20,24,26,28,33} ∪ [256,∞)` at `h = 5, 10`,
  and `{1} ∪ {16,18,20,24,26,28,30} ∪ [256,∞)` at `h = 20`.

The count 8 = `[G : ±D]` for `N = 85*3^{k+1}` is independent of `k` [D]. That
the lists are independent of `k` is [N] for `k = 1, 2` only.

### 4.4 Rational pivot indices for larger orbit sets [N]

- **O, r = 17, a = 1:** The candidate indices are `{1,2,3,4,5,8} ∪ [256,∞)` at
  `h in {17, 34, 68}`, and `{1,2,3,4,5,8,11} ∪ [256,∞)` at `h = 136`. The rational test leaves index 2 open.
- **O, r = 257:** each listed translate below 16 adds a rational direction in the computed example.

The displayed orbit calculations use `G = ±D`. Distribution relations can also tie translates in distinct orbits.

## 5. Rational support at the predicted translate

**Character calculations (Theorem 5.1 in the review).** A nonzero
character contribution can rule out a particular rational Euler-factor
cancellation. The first three calculations give this conclusion in their
stated families. The extensions in items 4–6 depend on the stated
conductor and order calculations. [Case-by-case qualifications](verify/B1-forcing-codex.md)

1. **Arm C** (`1 + zeta_k`, `N = 3^{k+1}`): `h = 3^k` divides `E/2`, so a
   nontrivial relevant `psi` exists, and for prime-power `N` it has no Euler
   factor.
2. **Arm D** (`zeta_k + 4`, `N = 5*3^{k+1}`): `psi_D = lambda_5 psi_3`, with
   full conductor `N`.
3. **Arm O, r = 5** (`N = 3*5^{a+1}`): at `h = 4*5^a`, `lambda_3 psi_5` with
   full conductor. At `h in {5^a, 2*5^a}` every relevant `psi` is trivial at
   3, but `psi(3) = psi_5(2)^{j'} ≠ 1` (`j'` odd, `3^4 ≢ 1 (mod 25)`).
4. **Arm O, r = F_n, n = 2, 3, 4** (`N = F_1 ... F_{n-1} F_n^{a+1}`, using
   `ord(c_n) = F_1...F_n`). The components are `x_i = psi_{F_i}(2)` and
   `y = 2`-part of `psi_r(2)`, at levels `h = F_n^a 2^j`, `0 ≤ j ≤ n+1`.
   For `2 ≤ i ≤ n-1` take `x_i = 1` with `psi_i` nontrivial on
   `G_i/D_i ≠ 1`; this needs `2^{i+1} < 2^{2^i}`. For `j ≤ n` take
   `x_1 = -1` and `y = -tau_2`, where `tau_2` is the order-`2^j` target
   (so `y = -1, 1` for `j = 0, 1`, and `y` has order `2^j ≤ 2^n` for
   `j ≥ 2`; then `y^{2^n} = 1`). For `j = n+1` take `x_1 = ±i` and `y` of
   order `2^{n+1}`. `psi_r` is nontrivial through its `F_n`-part of order
   `F_n^a`. Parities multiply to 1 and
   every component is nontrivial. The same pattern covers `r = 65537`.
5. **Arm O at r = 7 and at every arm-C-derived r** (`alpha_r = 1+zeta_k`,
   `N = 3^{k+1} m r^{e+a}`, all `l | mr` with `ord_l(2) | 3^k` odd, so
   `-1 ∉ D_l`). Take `psi_l` odd with `x_l = 1` for `l | m`. Let
   `x_3 ≠ 1` carry the 2-part of the target and a nontrivial 3-part,
   compensating with `x_r in mu_{3^k r^a}` so that `psi(2)` has order
   `h = r^a s`. If `3 ∤ s`, put a cube root `nu` on `x_3` and `nu^{-1}` on
   `x_r`. Fix parity with the free `psi_r(-1)`. This is checked by hand for `r = 7` at all four levels;
   the general case is a sketch.
6. **Arm Z, `Q = {3^b, 2^a}`** (`a ≥ 2`; uses CHS `ord(c_n) | F_1...F_n`).
   Among Fermat-factor primes, `G_l = D_l` only for `l = 5`. Take
   `x_{F_{a-1}}` of order `2^a`, `x_5 = -1` if `5 | N`, and `(x_3)_2 = -1`.
   **`{3^b, 5^c}`**: the relevant `psi` has full conductor at all three
   levels `h = 3^b 5^c 2^{0,1,2}`. **`{5^c, 2^a}`**: same pattern as 6.

The proposed converse (Corollary 5.2 in the review) would also have to
control divisibility of the unit class and its reduction at the selected
prime. Neither follows from the rational calculation. The successes at
individual row primes exclude failure at those primes. The synchronized
family in the [paper](../../../../writeups/excess.pdf) shows how shared
ancestry can force failure at other multicomponent rows.
