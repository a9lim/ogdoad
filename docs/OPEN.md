# Open mathematical problems

| Problem | What would settle it |
| --- | --- |
| [Isolated-dummy FIFO linking](#1-isolated-dummy-fifo-linking) | A strategy argument for every graph and both defender seats, or one graph and seat with a winning counterstrategy. |
| [Finite excess in transfinite nim multiplication](#2-finite-excess-in-transfinite-nim-multiplication) | Decide the range and boundedness of the literal ordinal excess. The rule predicting its value from the component support has counterexamples. |
| [Natural realization of finite misère quotients](#3-natural-realization-of-finite-misère-quotients) | Classify finite-octal realizations and determine the full misère quotient of Grundy's game. |

## 1. Isolated-dummy FIFO linking

**Question.** Adjoin one isolated dummy to a finite simple graph. Start with
every vertex untouched, an empty FIFO queue and score zero. Players alternate.
Opening an untouched vertex appends it to the queue and sets ko exactly when
the old queue was empty. With ko clear, a player may close the front vertex,
adding its number of untouched neighbors to the score modulo two. If neither
move is legal, a forced pass clears ko. Play ends when the queue and
untouched set are both empty. Can either designated defender force zero?

**Reduction.** For a complete schedule $h$, let $D(h)$ record which pairs
of real vertices have disjoint open-to-close intervals. The score is the dot
product of $D(h)$ with the graph's adjacency vector over $\mathbb F_2$.
For a fixed attacker policy on the score-erased history tree, a graph defeats
every reply exactly when the affine hull of its terminal vectors omits zero.
Thus it suffices to find an odd family of replies whose vectors sum to zero
for each policy. The matching-plus-isolates case holds for both seats and
suffices for Gold–Arf. An even edge count between every two cells of a
partition into pairs suffices for the second seat. A close-first attacker
also loses from the isolated-dummy root.

**Remaining step.** The paper isolates two features of a hypothetical
counterstrategy.

- For a separating linear functional, the *sheet* of an occurrence is its
  constant value on the continuation vectors there. At a rank-minimal
  sheet-one occurrence with the dummy untouched, the attacker opens a real
  vertex. Every legal reply has separator increment zero, and an odd parity
  contribution lies in the old queue. If the dummy has been spent, the
  minimum can instead be a defender node with closing blocked.
- Inside the corresponding odd strategy, a minimal score-zero failure has
  just two possible incoming defender moves. One closes a charged front.
  The other opens from a ko-protected singleton $[f]$ to $[f,x]$. At the
  resulting node the attacker selects a charged close.

The proposed *causal factor extension* would combine descendant continuation
directions with siblings at earlier defender choices in that same history.
Their odd family must cancel both the accumulated prefixes and the remaining
continuations. The two minima need not coincide. The outstanding selection
must respect the order in which the charged front and queued vertex appear.

**Evidence.** Lean checks public-policy duality, the matching theorem and the
normal forms. Exact minimax covers both seats on every nonisomorphic graph
through eight real vertices plus the dummy.
[Paper](../writeups/linking_affine.pdf) · [Lean entry point](../formal/Ogdoad/Papers/LinkingAffine.lean) · [Minimax oracle](../experiments/linking_game.py)

## 2. Finite excess in transfinite nim multiplication

**Question.** For an odd prime $p$, put $h=\operatorname{ord}_p(2)$.
Lenstra's tower selects $\kappa_h$ from the components $Q(h)$. Its excess
$m_p$ is the least nonnegative integer $m$ for which the ordinal
$[\kappa_h+m]$ has no $p$-th root in its own finite field.
Brackets denote ordinal addition. With finite tail $k_p$ in $\kappa_h$,
the nim-translation index for this ordinal is `k_p xor (k_p + m)`.
Is every $m_p$ in $\{0,1,4\}$? Is there any uniform bound?

**Reduction.** The proposed piecewise rule assigned zero whenever $Q(h)$
was not a singleton odd prime power, four at $h=2\cdot3^k$ ($k\ge1$),
and one on the remaining rows. For every $t\ge1$ there are primes of
residue degree $E_t=36\cdot37^{18t}109^{18t}$. Every such prime has
$Q(E_t)=\{37^{18t},109^{18t}\}$ and **positive** excess. The two towers
share the radicand $\kappa_9+4$. At synchronized levels their equal
half-norms put the selected sum in the product of proper-subfield unit
groups, even though it generates the full field. Nonzero translates by the
common base field recover primitive support in both coprime factors studied
in the paper. The first translate with full primary order at a given row
prime remains unknown. At each synchronized degree $E$, either some row has
excess one, or the order of the first translate's class modulo
proper-subfield units divides $(2^E-1)/\operatorname{rad}(2^E-1)$. Every
prime dividing that order is then a base-2 Wieferich prime of residue
degree $E$, and the order is $2^{o(E)}$ by the $abc$ inequality, whose
explicit form has a kernel-checked Lean proof. A lower bound $2^{\eta E+1}$
on that order for one fixed $\eta$ would give rows of excess one at every
large synchronized degree.

The other cases reduce to order tests on particular elements. Write
$F_{r,a}=\mathbb F_{2^{r^a b_r}}$, where $b_r$ is the degree of the radicand
$\alpha_r$ over $\mathbb F_2$. For the cubic cases put $s=3^k$ and
$z=\kappa_s$.

| Case | Selected order still to determine |
| --- | --- |
| Singleton even part of $Z$ | Does the class of $c_n=2^{2^n}$ in the units of its quadratic field extension modulo the preceding field's units have order $2^{2^n}+1$ for every $n\ge0$? |
| Ordinary $O$, singleton $r^a$ for an odd prime $r\ne3$ | Does the class of $\kappa_{r^a}+1$ in $F_{r,a}^{\times}/F_{r,a-1}^{\times}$ have full primary order at every prime divisor of the quotient order other than $r$? |
| Cubic $C$, $h=s$ | Does $z+z^{-1}$ generate $\mathbb F_{2^s}^{\times}$? |
| Exceptional $D$, $h=2s$ | Is the order of $(z^2+z+z^s)^{2^s-1}$ divisible by $\Phi_{2s}(2)/3$? |

**Remaining step.** To decide a row, evaluate the selected element's
$p$-power character. In a field with unit group of order $N$, the test for a
nonpower is $\beta^{N/p}\ne1$. A strict ancestor of degree indivisible by
$h$ has trivial $p$-coordinate. Conjugates and multiplicative combinations
of one marked phase only give powers of that phase. An ancestry argument
still needs an independently evaluable coordinate or identity.

The following gaps give specific ways to disprove the range assertion.
Each line describes possibilities, with $a,k\ge1$.

| Residue degree | Possible ordinal excess |
| --- | --- |
| $4\cdot5^a$ or $3^k$ | $1$ or at least $16$ |
| $2\cdot3^k$ | $4$ or at least $16$ |
| $4\cdot3^k$ | $0$ or at least $12$ |
| $8\cdot3^k$ | $0,2,8,10$ or at least $16$ |

A failure of $C$ or $D$, or a positive excess in either mixed cubic family,
would give a value outside the proposed range. Existence in those branches
is open. Absolute boundedness also has an exact criterion. Let
$B_a=2^{2^a}$ and let $C_a$ be the finite nimbers below $B_a$. The line
$\kappa_h+C_a$ contains a nonpower in $\mathbb F_2(\kappa_h)C_a$ exactly
when $m_p<B_a-(k_p\bmod B_a)$. The tail is zero or a power of two, so the
threshold is at least $B_a/2$. Boundedness is equivalent to one fixed $a$
working for every prime.

**Evidence.** The synchronized family and gap theorems are paper proofs.
Lean checks the equal-norm algebra, synchronization, prime existence and
specified orbit identities. The Conway specialization is a paper argument.
OEIS supplies the rows through 709, with separate certificates at 359, 719
and 727. The larger row searches test individual primes. Under the model of independent, uniform selected coordinates, a row fails
with probability $1/p$. The model supplies no probabilities for the literal tower.
[Paper](../writeups/excess.pdf) · [Lean entry point](../formal/Ogdoad/Papers/Excess.lean) · [Certificates](../experiments/certificates/README.md) · [Searches and research notes](../experiments/excess_search/README.md)

## 3. Natural realization of finite misère quotients

**Questions.** In a universe closed under options and disjunctive sum, two
positions have the same quotient value when adding any context in that
universe gives them the same misère outcome. Let $Q$ be the resulting
monoid and $P$ its previous-player wins. Given a finite reduced pair
$(Q,P)$, decide whether a finite-code octal game realizes it. A positive
answer must give a code and a quotient map for every heap size. Separately,
determine the quotient of Grundy's game, where a move splits one heap into
two unequal positive heaps.

**Reduction.** Siegel characterizes abstract realizability by a valid
transition table. In such a table the complete set of option values
determines the value of the position. A fixed code and table therefore
give a unique partial sequence of heap values. Exact realization requires
that this sequence continue for all heaps, that its records belong to the
table, and that its values generate $Q$. The difficulty is uniformity.
Activating a move at one octal offset also activates its translates at
larger heaps.

| Case | What the reduction gives |
| --- | --- |
| No splits | A code of length $d$ uses only the last $d$ heap values beyond its prefix. A fixed finite target is decidable by finite-state iteration and table enumeration. |
| A proposed periodic trace, splits allowed | For a word periodic from $N$ with period $p$, check the prefix and one record period starting at $2N+p+d$. Any realized word of this form has a realizing code of length at most $3N+2p$. |
| Split traces | Arbitrary partial decoders have $\Pi^0_1$-complete totality even for `0.7`. Every nontrivial valid table accepts a parity trace for that code. For a two-element target, total split traces repeat every two steps from heap one. |
| Ordinary subtraction, digits in $\{0,3\}$ | Exactly the trivial, two-element and tame $T_r$ quotients occur. For $r\ge2$, $2^{r-1}$ consecutive threes realize $T_r$. |

Allowing finitely many rules tied to particular heap sizes and a unary tail
realizes every nontrivial finite valid target in that larger class. The inert
padding heap obstructs copying that construction directly into an octal code
when the quotient has more than two elements.

**Remaining steps.**

- **Octal synthesis.** Decide totality for a fixed valid table and split
  code. For unrestricted synthesis, bound the periodic complexity needed
  and cover possible nonperiodic realizations, or prove undecidability.
  Within Siegel's classification for $|P|=2$, the tame extensions of
  $R_8$ remain a concrete test. The base $R_8$ is realized by `0.75`.
- **Grundy's game.** The universes generated by heaps through 12, 13 and
  18 have exact quotient orders 6, 12 and 24, respectively, allowing
  arbitrarily many copies of those heaps. A finite full quotient would
  contain a heap whose option values include the square of its own value.
  Its successive positive powers have eventual period at least two. To
  settle the game, prove a presentation and outcome map valid for every
  heap, or construct infinitely many pairwise distinguishable positions
  with separating contexts inside the Grundy universe. The missing canonical
  mate of heap 13 prevents a general appeal to closure under mates.

**Evidence.** Lean checks the transition and periodic-record calculus, the
compressed masks, the subtraction outcome law, and the finite-color core of
the Grundy constraint. The heap-prefix presentations and their separating
rows are paper proofs. Bounded search signatures compare only the contexts
tested.
[Paper](../writeups/misere_natural_realization.pdf) · [Lean entry point](../formal/Ogdoad/Papers/MisereNaturalRealization.lean) · [Theorem map](../formal/README.md)
