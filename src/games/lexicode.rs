//! Binary and nim-alphabet lexicodes with explicit turning-game witnesses.
//!
//! The binary lexicode `L(n,d)` scans `F₂ⁿ` in lexicographic order and keeps
//! each vector whose Hamming distance from the accepted code is at least `d`.
//! Conway--Sloane prove that the result is linear and is the P-set of a turning
//! game. [`LexicodeTurningGame`] exposes that finite game, while [`lexicode`]
//! constructs the same code incrementally as a [`BinaryCode`].
//!
//! After accepting a code `C`, let
//! `Forbidden = ⋃_{c∈C} { m : d(m,c) < d }` be the union of radius-`(d−1)` Hamming
//! balls. The next greedy codeword is exactly `mex(Forbidden)` — the least vector not
//! excluded ([`crate::games::grundy::mex`]). The Conway–Sloane turning-game
//! witness uses binary words as positions, with moves to smaller words differing
//! in fewer than `d` coordinates; its bounded Grundy computation has the
//! lexicode exactly at value zero.
//!
//! Coordinate `0` is the most significant digit, so packed integers increase in
//! lexicographic order. The base-`2^k` path returns [`NimLexicode`] and reports
//! additive and scalar closure explicitly; only Fermat-power alphabet sizes form
//! represented nimber fields.

use crate::forms::BinaryCode;
use crate::scalar::nim_mul;
use std::collections::HashSet;

/// Backstop on the incremental search (codeword comparisons), mirroring
/// [`crate::forms::AUTO_NODE_BUDGET`]: past it, [`lexicode`] reports `None` rather
/// than running unbounded — an honest budget, not a silent cap.
pub const LEXICODE_NODE_BUDGET: u128 = 50_000_000_000;

/// Backstop for the literal base-`2^k` greedy scan.
pub const NIM_LEXICODE_NODE_BUDGET: u128 = 5_000_000_000;

/// Backstop for the explicit Conway-Sloane turning-game witness.
///
/// This is intentionally much lower than [`LEXICODE_NODE_BUDGET`]: the turning-game
/// graph is the formalization/witness path, while [`lexicode`] remains the optimized
/// production code constructor.
pub const LEXICODE_TURNING_GAME_NODE_BUDGET: u128 = 200_000_000;

const LEXICODE_TURNING_GAME_MAX_GRUNDY_LEN: usize = 20;
const LEXICODE_TURNING_GAME_MAX_EXPLICIT_GRAPH_LEN: usize = 14;

/// The Conway-Sloane turning game whose P-positions are the binary lexicode
/// `L(n,d)`.
///
/// A position is a binary word, packed in the same lexicographic order used by
/// [`lexicode_naive`] (coordinate 0 is the most significant bit). A legal move from
/// `from` to `to` is allowed exactly when `to < from` and the changed coordinate set
/// has cardinality `1, …, d-1`. Equivalently, the turning sets are all coordinate
/// subsets with size `< d`. The bounded Grundy methods below make Conway-Sloane's
/// theorem executable for finite witnesses without replacing the optimized
/// [`lexicode`] constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LexicodeTurningGame {
    word_len: usize,
    min_distance: usize,
}

impl LexicodeTurningGame {
    /// Build the binary turning game for `L(n,d)`.
    ///
    /// Returns `None` for zero length or lengths that no longer fit in the crate's
    /// packed `u32` binary-code witness representation.
    pub fn new(word_len: usize, min_distance: usize) -> Option<Self> {
        if word_len == 0 || word_len >= u32::BITS as usize {
            return None;
        }
        Some(Self {
            word_len,
            min_distance,
        })
    }

    /// The binary block length.
    pub fn len(&self) -> usize {
        self.word_len
    }

    /// Whether the block length is zero. Always false for values built by [`Self::new`].
    pub fn is_empty(&self) -> bool {
        self.word_len == 0
    }

    /// The minimum-distance parameter `d`.
    pub fn min_distance(&self) -> usize {
        self.min_distance
    }

    /// Number of packed binary positions in the finite length-`n` truncation.
    pub fn position_count(&self) -> u128 {
        1u128 << self.word_len
    }

    /// Whether `position` is a valid packed word for this game.
    pub fn is_position(&self, position: u32) -> bool {
        position < (1u32 << self.word_len)
    }

    /// Check the Conway-Sloane legal move relation.
    pub fn is_legal_move(&self, from: u32, to: u32) -> bool {
        if !self.is_position(from) || !self.is_position(to) || to >= from {
            return false;
        }
        let changed = (from ^ to).count_ones() as usize;
        changed > 0 && changed < self.min_distance
    }

    /// Turning masks, i.e. nonempty changed-coordinate sets of size `< d`.
    ///
    /// The returned masks are packed in the same bit order as positions. `None`
    /// means the explicit witness exceeded `node_budget`.
    pub fn turning_masks_bounded(&self, node_budget: u128) -> Option<Vec<u32>> {
        let mut budget = node_budget;
        self.turning_masks_with_budget(&mut budget)
    }

    /// Legal moves from one packed position.
    ///
    /// `None` means `from` is outside the finite truncation or the explicit witness
    /// exceeded `node_budget`.
    pub fn moves_bounded(&self, from: u32, node_budget: u128) -> Option<Vec<u32>> {
        if !self.is_position(from) {
            return None;
        }
        let mut out: Vec<u32> = self
            .turning_masks_bounded(node_budget)?
            .into_iter()
            .filter_map(|turn| {
                let to = from ^ turn;
                (to < from).then_some(to)
            })
            .collect();
        out.sort_unstable();
        Some(out)
    }

    /// The explicit acyclic game graph (`succ[v]` are legal moves from `v`) for
    /// small witnesses.
    ///
    /// This is deliberately narrower than [`Self::grundy_values_bounded`], because
    /// materializing all edges is only useful for tests and inspection.
    pub fn successors_bounded(&self, node_budget: u128) -> Option<Vec<Vec<usize>>> {
        if self.word_len > LEXICODE_TURNING_GAME_MAX_EXPLICIT_GRAPH_LEN {
            return None;
        }
        let size = 1usize << self.word_len;
        let mut budget = node_budget;
        let turn_masks = self.turning_masks_with_budget(&mut budget)?;
        let ops = (size as u128).checked_mul(turn_masks.len() as u128)?;
        if ops > budget {
            return None;
        }
        let mut succ = vec![Vec::new(); size];
        for (from, moves) in succ.iter_mut().enumerate() {
            let from = from as u32;
            for &turn in &turn_masks {
                let to = from ^ turn;
                if to < from {
                    moves.push(to as usize);
                }
            }
            moves.sort_unstable();
        }
        Some(succ)
    }

    /// Grundy values for the explicit Conway-Sloane game, computed directly from
    /// the acyclic move relation.
    ///
    /// `None` means the finite witness is too large for this explicit SG route or
    /// exceeds `node_budget`.
    pub fn grundy_values_bounded(&self, node_budget: u128) -> Option<Vec<u128>> {
        if self.word_len > LEXICODE_TURNING_GAME_MAX_GRUNDY_LEN {
            return None;
        }
        let size = 1usize << self.word_len;
        let mut budget = node_budget;
        let turn_masks = self.turning_masks_with_budget(&mut budget)?;
        let ops = (size as u128).checked_mul(turn_masks.len() as u128)?;
        if ops > budget {
            return None;
        }
        let mut values = Vec::with_capacity(size);
        for from in 0..size {
            let from = from as u32;
            let option_values = turn_masks.iter().filter_map(|&turn| {
                let to = from ^ turn;
                (to < from).then(|| values[to as usize])
            });
            values.push(crate::games::grundy::mex(option_values));
        }
        Some(values)
    }

    /// Packed P-positions (`g = 0`) of the explicit turning game.
    pub fn p_positions_bounded(&self, node_budget: u128) -> Option<Vec<u32>> {
        Some(
            self.grundy_values_bounded(node_budget)?
                .into_iter()
                .enumerate()
                .filter_map(|(position, g)| (g == 0).then_some(position as u32))
                .collect(),
        )
    }

    fn turning_masks_with_budget(&self, budget: &mut u128) -> Option<Vec<u32>> {
        let max_weight = self.min_distance.saturating_sub(1).min(self.word_len);
        let mut masks = Vec::new();
        for weight in 1..=max_weight {
            collect_turn_masks(self.word_len, weight, 0, 0, &mut masks, budget)?;
        }
        Some(masks)
    }
}

/// Build the Conway-Sloane turning-game witness for the binary lexicode `L(n,d)`.
pub fn lexicode_turning_game(n: usize, d: usize) -> Option<LexicodeTurningGame> {
    LexicodeTurningGame::new(n, d)
}

/// A greedy lexicode over the nim alphabet `{0, …, 2^k-1}`.
///
/// Codewords are stored as packed base-`2^k` integers in lexicographic order. The
/// constructor [`nim_lexicode_naive`] discovers and verifies closure under
/// coordinatewise nim-addition (XOR). [`NimLexicode::is_closed_under_nim_scalars`]
/// then asks the stronger question: whether scalar multiplication by every alphabet
/// symbol, using finite nim multiplication coordinatewise, stays inside the alphabet
/// and the code. That is the executable Conway-Sloane Fermat-base linearity witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NimLexicode {
    base_exp: usize,
    word_len: usize,
    min_distance: usize,
    words: Vec<u128>,
}

impl NimLexicode {
    /// The exponent `k` in the alphabet size `2^k`.
    pub fn base_exp(&self) -> usize {
        self.base_exp
    }

    /// The alphabet size `2^k`.
    pub fn base(&self) -> u128 {
        1u128 << self.base_exp
    }

    /// The block length.
    pub fn len(&self) -> usize {
        self.word_len
    }

    /// Whether the block length is zero.
    pub fn is_empty(&self) -> bool {
        self.word_len == 0
    }

    /// The minimum-distance parameter used by the greedy construction.
    pub fn min_distance(&self) -> usize {
        self.min_distance
    }

    /// Number of codewords.
    pub fn word_count(&self) -> usize {
        self.words.len()
    }

    /// Packed base-`2^k` codewords in lexicographic order.
    pub fn packed_words(&self) -> &[u128] {
        &self.words
    }

    /// Decoded codewords, coordinate 0 first.
    pub fn words(&self) -> Vec<Vec<u128>> {
        self.words
            .iter()
            .map(|&w| decode_word(w, self.base(), self.word_len))
            .collect()
    }

    /// The F2-dimension forced by nim-additive closure, when the size is a power of 2.
    pub fn f2_dimension(&self) -> Option<usize> {
        self.words
            .len()
            .is_power_of_two()
            .then(|| self.words.len().trailing_zeros() as usize)
    }

    /// Verify closure under coordinatewise nim-addition (XOR).
    pub fn is_closed_under_nim_add(&self) -> bool {
        let set: HashSet<u128> = self.words.iter().copied().collect();
        let base = self.base();
        self.words.iter().all(|&a| {
            self.words
                .iter()
                .all(|&b| set.contains(&nim_add_packed(a, b, base, self.word_len)))
        })
    }

    /// Verify closure under coordinatewise scalar multiplication by every alphabet
    /// symbol, using finite nim multiplication.
    pub fn is_closed_under_nim_scalars(&self) -> bool {
        let set: HashSet<u128> = self.words.iter().copied().collect();
        let base = self.base();
        (0..base).all(|s| {
            self.words.iter().all(|&w| {
                nim_scalar_mul_packed(s, w, base, self.word_len).is_some_and(|sw| set.contains(&sw))
            })
        })
    }

    /// Whether the alphabet size is a Fermat power `2^(2^r)`, i.e. the represented
    /// finite nimbers below `base` form a field under nim multiplication.
    pub fn has_nim_field_base(&self) -> bool {
        self.base_exp.is_power_of_two()
    }
}

/// Decode the integer `mask` into a length-`n` codeword row (coordinate 0 = MSB), the
/// `Vec<u8>` form [`BinaryCode::new`] expects.
fn mask_to_row(mask: u32, n: usize) -> Vec<u8> {
    (0..n).map(|i| ((mask >> (n - 1 - i)) & 1) as u8).collect()
}

fn checked_pow_u128(base: u128, exp: usize) -> Option<u128> {
    let mut acc = 1u128;
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Some(acc)
}

fn collect_turn_masks(
    n: usize,
    weight: usize,
    start: usize,
    mask: u32,
    out: &mut Vec<u32>,
    budget: &mut u128,
) -> Option<()> {
    if weight == 0 {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        out.push(mask);
        return Some(());
    }
    if n - start < weight {
        return Some(());
    }
    for bit in start..=n - weight {
        collect_turn_masks(n, weight - 1, bit + 1, mask | (1u32 << bit), out, budget)?;
    }
    Some(())
}

fn decode_word(mut code: u128, base: u128, n: usize) -> Vec<u128> {
    let bits = base.trailing_zeros();
    let mask = base - 1;
    let mut out = vec![0u128; n];
    for slot in out.iter_mut().rev() {
        *slot = code & mask;
        code >>= bits;
    }
    out
}

fn hamming_distance_packed(mut a: u128, mut b: u128, base: u128, n: usize) -> usize {
    let bits = base.trailing_zeros();
    let mask = base - 1;
    let mut dist = 0usize;
    for _ in 0..n {
        if a & mask != b & mask {
            dist += 1;
        }
        a >>= bits;
        b >>= bits;
    }
    dist
}

fn nim_add_packed(a: u128, b: u128, _base: u128, _n: usize) -> u128 {
    a ^ b
}

fn nim_scalar_mul_packed(scalar: u128, mut word: u128, base: u128, n: usize) -> Option<u128> {
    let bits = base.trailing_zeros();
    let mask = base - 1;
    let mut out = 0u128;
    for coordinate in 0..n {
        let digit = nim_mul(scalar, word & mask);
        if digit >= base {
            return None;
        }
        out |= digit << (coordinate as u32 * bits);
        word >>= bits;
    }
    Some(out)
}

/// A GF(2) basis of the span of `vectors` (integers as bit-vectors), by XOR
/// elimination keyed on the highest set bit.
fn bitmask_basis(vectors: &[u32]) -> Vec<u32> {
    let mut basis: Vec<u32> = Vec::new();
    for &v in vectors {
        let mut x = v;
        for &b in &basis {
            let hb = 31 - b.leading_zeros();
            if (x >> hb) & 1 == 1 {
                x ^= b;
            }
        }
        if x != 0 {
            basis.push(x);
        }
    }
    basis
}

/// The **literal** greedy lexicode `L(n, d)` for small `n` (`≤ 14`): scan every
/// vector of `F₂ⁿ` in lexicographic order, keep those at Hamming distance `≥ d` from
/// all kept so far, then **discover-don't-assert** — verify the kept set is closed
/// under XOR (the linearity theorem) and return `None` on a closure failure (which
/// would *falsify* linearity rather than hide it). The reference implementation that
/// pins the production [`lexicode`]. `None` for `n = 0` or `n > 14` (the `2ⁿ`
/// budget) and on a closure failure.
pub fn lexicode_naive(n: usize, d: usize) -> Option<BinaryCode> {
    if n == 0 || n > 14 {
        return None;
    }
    let size: u32 = 1u32 << n;
    let mut kept: Vec<u32> = Vec::new();
    for m in 0..size {
        if kept.iter().all(|&c| (m ^ c).count_ones() as usize >= d) {
            kept.push(m);
        }
    }
    // discover-don't-assert: the kept set must be linear (Conway–Sloane).
    let set: std::collections::HashSet<u32> = kept.iter().copied().collect();
    for &a in &kept {
        for &b in &kept {
            if !set.contains(&(a ^ b)) {
                return None;
            }
        }
    }
    let basis = bitmask_basis(&kept);
    BinaryCode::new(n, basis.iter().map(|&v| mask_to_row(v, n)).collect())
}

/// The production lexicode `L(n, d)`, built incrementally on linearity: the next
/// generator is the lex-least vector `v` whose coset `v + C` has minimum weight `≥ d`
/// (i.e. `d(v, C) ≥ d`).
///
/// Rather than recompute `d(v, C)` by scanning codewords, it carries the whole
/// distance array `dist[v] = d(v, C)` and updates it in one `O(2ⁿ)` pass per
/// generator via the coset recurrence
///
/// ```text
/// d(v, C ∪ (g ⊕ C)) = min( d(v, C), d(v ⊕ g, C) )
/// ```
///
/// (safe to apply in place: the `g`-twin's stale read only ever re-supplies a term
/// already in the `min`). The generator cursor is monotone — a vector killed to
/// `dist < d` never revives, since `dist` only decreases — so the total scan is a
/// single sweep. Budgeted by [`LEXICODE_NODE_BUDGET`] (`None` past it). `None` for
/// `n = 0` or `n > 26` (the `2ⁿ`-byte distance array).
///
/// # Examples
///
/// Conway and Sloane prove that `L(n,d)` is linear and is the set of
/// `P`-positions of a turning game. For `L(7,3)`, the `[7,4,3]` Hamming code,
/// the example checks on this one finite instance that the literal greedy scan,
/// the turning game's `P`-positions, and [`lexicode`] agree in size, and that
/// the scanned words are closed under XOR.
///
/// ```
/// use ogdoad::games::{lexicode, lexicode_turning_game, LEXICODE_TURNING_GAME_NODE_BUDGET};
///
/// let code = lexicode(7, 3).unwrap();
/// assert_eq!((code.len(), code.dim(), code.minimum_distance()), (7, 4, Some(3)));
///
/// // The greedy scan: keep each word at distance >= 3 from the words kept so far.
/// let mut greedy: Vec<u32> = Vec::new();
/// for word in 0..1u32 << 7 {
///     if greedy.iter().all(|&kept| (word ^ kept).count_ones() >= 3) {
///         greedy.push(word);
///     }
/// }
/// assert_eq!(greedy.len(), 1 << code.dim());
/// assert!(greedy.iter().all(|&a| greedy.iter().all(|&b| greedy.contains(&(a ^ b)))));
///
/// // The explicit turning game has exactly these words as its P-positions.
/// let game = lexicode_turning_game(7, 3).unwrap();
/// let p = game.p_positions_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET).unwrap();
/// assert_eq!(p, greedy);
///
/// // The explicit witness has an explicit budget; exhaustion is None, not a negative result.
/// assert!(game.turning_masks_bounded(1).is_none());
/// ```
pub fn lexicode(n: usize, d: usize) -> Option<BinaryCode> {
    lexicode_bounded(n, d, LEXICODE_NODE_BUDGET)
}

/// [`lexicode`] with an explicit operation budget (distance-array reads/writes).
pub fn lexicode_bounded(n: usize, d: usize, node_budget: u128) -> Option<BinaryCode> {
    if n == 0 || n > 26 {
        return None;
    }
    let size: usize = 1usize << n;
    // dist[v] = d(v, C); initially C = {0}, so dist[v] = weight(v).
    let mut dist: Vec<u8> = (0..size).map(|v| (v as u32).count_ones() as u8).collect();
    let mut basis: Vec<u32> = Vec::new();
    let mut budget = node_budget;
    let mut cursor: usize = 1; // v = 0 is already in the code (dist 0)
    loop {
        // lex-least v ≥ cursor still at distance ≥ d from the code is the next generator.
        while cursor < size && (dist[cursor] as usize) < d {
            cursor += 1;
        }
        if cursor >= size {
            break;
        }
        let g = cursor;
        basis.push(g as u32);
        // dist[v] ← min(dist[v], dist[v ⊕ g]) over the whole array (one pass).
        for v in 0..size {
            if budget == 0 {
                return None;
            }
            budget -= 1;
            let alt = dist[v ^ g];
            if alt < dist[v] {
                dist[v] = alt;
            }
        }
        cursor += 1;
    }
    BinaryCode::new(n, basis.iter().map(|&g| mask_to_row(g, n)).collect())
}

/// Literal greedy lexicode over the nim alphabet `{0, …, 2^k-1}`.
///
/// This is the base-`2^k` analogue of [`lexicode_naive`]: scan all length-`n` words
/// in lexicographic order, keep a word iff it is Hamming distance at least `d` from
/// every kept word, then verify closure under coordinatewise nim-addition. A closure
/// failure returns `None` rather than being papered over. The stronger field-linearity
/// check is exposed by [`NimLexicode::is_closed_under_nim_scalars`].
///
/// # Examples
///
/// Over the alphabet `{0,1,2,3}` (a Fermat-power nimber field) the length-2,
/// distance-2 lexicode is closed under nim scalars; over the 8-letter alphabet
/// nim multiplication leaves the alphabet, so scalar closure fails.
///
/// ```
/// use ogdoad::games::nim_lexicode_naive;
///
/// let base4 = nim_lexicode_naive(2, 2, 2).unwrap();
/// assert_eq!(base4.words(), (0..4).map(|a| vec![a, a]).collect::<Vec<_>>());
/// assert!(base4.has_nim_field_base() && base4.is_closed_under_nim_scalars());
///
/// let base8 = nim_lexicode_naive(3, 2, 2).unwrap();
/// assert!(base8.is_closed_under_nim_add());
/// assert!(!base8.has_nim_field_base() && !base8.is_closed_under_nim_scalars());
/// ```
pub fn nim_lexicode_naive(base_exp: usize, n: usize, d: usize) -> Option<NimLexicode> {
    nim_lexicode_naive_bounded(base_exp, n, d, NIM_LEXICODE_NODE_BUDGET)
}

/// [`nim_lexicode_naive`] with an explicit comparison budget.
pub fn nim_lexicode_naive_bounded(
    base_exp: usize,
    n: usize,
    d: usize,
    node_budget: u128,
) -> Option<NimLexicode> {
    if base_exp == 0 || base_exp >= u128::BITS as usize || n == 0 {
        return None;
    }
    let base = 1u128 << base_exp;
    let size = checked_pow_u128(base, n)?;
    let mut budget = node_budget;
    let mut kept = Vec::new();
    for word in 0..size {
        let mut keep = true;
        for &c in &kept {
            if budget == 0 {
                return None;
            }
            budget -= 1;
            if hamming_distance_packed(word, c, base, n) < d {
                keep = false;
                break;
            }
        }
        if keep {
            kept.push(word);
        }
    }
    let code = NimLexicode {
        base_exp,
        word_len: n,
        min_distance: d,
        words: kept,
    };
    code.is_closed_under_nim_add().then_some(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forms::{extended_hamming_code, golay_code, hamming_code};
    use crate::games::grundy::{grundy_graph, mex};

    /// Brute-force greedy kept-set as raw masks (for the mex witness).
    fn greedy_masks(n: usize, d: usize) -> Vec<u32> {
        let mut kept: Vec<u32> = Vec::new();
        for m in 0..(1u32 << n) {
            if kept.iter().all(|&c| (m ^ c).count_ones() as usize >= d) {
                kept.push(m);
            }
        }
        kept
    }

    #[test]
    fn greedy_step_is_mex_of_the_forbidden_balls() {
        // At every step the next kept vector is mex(Forbidden), Forbidden = the union
        // of radius-(d−1) balls around the kept codewords. Reconstruct the greedy scan
        // purely through `mex` and check it reproduces the direct scan.
        let (n, d) = (6usize, 3usize);
        let direct = greedy_masks(n, d);

        let mut kept: Vec<u32> = Vec::new();
        loop {
            // Forbidden = vectors within distance < d of some kept codeword.
            let forbidden: Vec<u128> = (0..(1u32 << n))
                .filter(|&m| kept.iter().any(|&c| ((m ^ c).count_ones() as usize) < d))
                .map(u128::from)
                .collect();
            let next = mex(forbidden);
            if next >= (1u128 << n) {
                break; // every remaining vector is forbidden — scan complete
            }
            kept.push(next as u32);
        }
        assert_eq!(
            kept, direct,
            "mex reconstruction must equal the greedy scan"
        );
    }

    #[test]
    fn turning_game_moves_are_lower_hamming_turns() {
        let game = lexicode_turning_game(4, 3).unwrap();
        assert_eq!(game.len(), 4);
        assert_eq!(game.min_distance(), 3);
        assert_eq!(game.position_count(), 16);

        assert!(game.is_legal_move(0b1011, 0b1001)); // change one coordinate
        assert!(game.is_legal_move(0b1011, 0b0001)); // change two coordinates
        assert!(!game.is_legal_move(0b1011, 0b1111)); // not lexicographically lower
        assert!(!game.is_legal_move(0b1011, 0b0000)); // distance 3 is not a turn
        assert!(!game.is_legal_move(0b1011, 0b1011)); // no pass move

        assert_eq!(
            game.moves_bounded(0b1011, LEXICODE_TURNING_GAME_NODE_BUDGET)
                .unwrap(),
            vec![0b0001, 0b0010, 0b0011, 0b0111, 0b1000, 0b1001, 0b1010]
        );
    }

    #[test]
    fn turning_game_successors_match_generic_grundy_graph() {
        let game = lexicode_turning_game(5, 3).unwrap();
        let succ = game
            .successors_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET)
            .unwrap();
        let direct = game
            .grundy_values_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET)
            .unwrap();
        assert_eq!(grundy_graph(&succ).unwrap(), direct);
    }

    #[test]
    fn turning_game_p_positions_are_the_lexicode() {
        for n in 1..=9 {
            for d in 1..=4 {
                let game = lexicode_turning_game(n, d).unwrap();
                let p_positions = game
                    .p_positions_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET)
                    .unwrap();
                assert_eq!(
                    p_positions,
                    greedy_masks(n, d),
                    "turning-game P-positions vs greedy scan at (n={n}, d={d})"
                );
            }
        }
    }

    #[test]
    fn turning_game_code_witnesses_hamming_examples() {
        let h = lexicode_turning_game(7, 3)
            .unwrap()
            .p_positions_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET)
            .unwrap();
        assert_eq!(h, greedy_masks(7, 3));

        let eh = lexicode_turning_game(8, 4)
            .unwrap()
            .p_positions_bounded(LEXICODE_TURNING_GAME_NODE_BUDGET)
            .unwrap();
        assert_eq!(eh, greedy_masks(8, 4));
    }

    #[test]
    fn turning_game_budget_is_honest() {
        let game = lexicode_turning_game(8, 4).unwrap();
        assert!(game.turning_masks_bounded(1).is_none());
        assert!(game.grundy_values_bounded(1).is_none());
    }

    #[test]
    fn naive_and_production_agree_for_small_n() {
        // The literal greedy scan pins the production (distance-array) route.
        for n in 1..=12 {
            for d in 1..=4 {
                let a = lexicode_naive(n, d);
                let b = lexicode(n, d);
                assert_eq!(a, b, "lexicode_naive vs lexicode at (n={n}, d={d})");
            }
        }
    }

    #[test]
    fn distance_one_is_the_full_space_and_two_is_even_weight() {
        // d = 1: no constraint ⇒ all of F₂ⁿ.
        let full = lexicode(5, 1).unwrap();
        assert_eq!(full.len(), 5);
        assert_eq!(full.dim(), 5);
        // d = 2: the even-weight code [n, n−1, 2].
        let even = lexicode(5, 2).unwrap();
        assert_eq!((even.len(), even.dim()), (5, 4));
        assert_eq!(even.minimum_distance(), Some(2));
    }

    #[test]
    fn nim_lexicode_repetition_codes_are_nim_add_closed() {
        for base_exp in 1..=4 {
            let code = nim_lexicode_naive(base_exp, 2, 2).unwrap();
            let base = 1usize << base_exp;
            assert_eq!(code.word_count(), base);
            assert_eq!(code.f2_dimension(), Some(base_exp));
            assert!(code.is_closed_under_nim_add());
            assert_eq!(
                code.words(),
                (0..base as u128).map(|a| vec![a, a]).collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn nim_lexicode_scalar_linearity_detects_fermat_bases() {
        let base4 = nim_lexicode_naive(2, 2, 2).unwrap();
        assert!(base4.has_nim_field_base());
        assert!(base4.is_closed_under_nim_scalars());

        let base16 = nim_lexicode_naive(4, 2, 2).unwrap();
        assert!(base16.has_nim_field_base());
        assert!(base16.is_closed_under_nim_scalars());

        let base8 = nim_lexicode_naive(3, 2, 2).unwrap();
        assert!(!base8.has_nim_field_base());
        assert!(!base8.is_closed_under_nim_scalars());
    }

    #[test]
    fn lexicode_reproduces_hamming_codes() {
        // [7,4,3] Hamming and [8,4,4] extended Hamming as lexicodes.
        let h = lexicode(7, 3).unwrap();
        assert_eq!((h.len(), h.dim(), h.minimum_distance()), (7, 4, Some(3)));
        let eh = lexicode(8, 4).unwrap();
        assert_eq!((eh.len(), eh.dim(), eh.minimum_distance()), (8, 4, Some(4)));
        // Compare the permutation-invariant weight enumerator because the bit
        // order may differ between constructors.
        assert_eq!(h.weight_enumerator(), hamming_code().weight_enumerator());
        assert_eq!(
            eh.weight_enumerator(),
            extended_hamming_code().weight_enumerator()
        );
    }

    #[test]
    fn lexicode_24_8_is_golay_and_chains_to_a_lattice_with_roots() {
        let g = lexicode(24, 8).expect("lexicode(24,8) within budget");
        // The [24,12,8] doubly-even self-dual predicate bundle.
        assert_eq!(g.len(), 24);
        assert_eq!(g.dim(), 12);
        assert_eq!(g.minimum_distance(), Some(8));
        assert!(g.is_doubly_even());
        assert!(g.is_self_dual());
        // Match the canonical Golay code's weight distribution.
        assert_eq!(g.weight_enumerator(), golay_code().weight_enumerator());

        // Construction A is even unimodular of rank 24 and has roots.
        let lattice = g
            .construction_a()
            .expect("doubly-even self-dual ⇒ integral Gram");
        assert!(lattice.is_even());
        assert!(lattice.is_unimodular());
        let roots = lattice.short_vectors(2).expect("definite ⇒ enumerable");
        assert!(
            !roots.is_empty(),
            "Golay Construction A has roots, unlike Leech"
        );
    }

    #[test]
    fn exhausted_budgets_refuse_instead_of_truncating() {
        assert!(lexicode_bounded(10, 3, 1).is_none());
        assert_eq!(lexicode_bounded(7, 3, 1_000_000), lexicode(7, 3));
        assert!(nim_lexicode_naive_bounded(2, 3, 2, 1).is_none());
        assert_eq!(
            nim_lexicode_naive_bounded(2, 3, 2, 1_000_000),
            nim_lexicode_naive(2, 3, 2)
        );
    }
}
