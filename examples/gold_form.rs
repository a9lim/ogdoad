//! The Gold form, built out of game operations, and its Arf invariants. Run with:
//!   cargo run --release --example gold_form
//!
//! Conway's Turning Corners *is* nim-multiplication, so three operations on
//! Grundy values are realized by games:
//!
//! - `⊗`, the nim-product: a Turning-Corners Grundy value;
//! - `v ↦ v²`, Frobenius: the diagonal of Turning Corners;
//! - `⊕`, XOR: the disjunctive sum of single-coin positions.
//!
//! The trace `Tr(x) = x ⊕ x² ⊕ … ⊕ x^(2^(m-1))` iterates the last two, so the
//! Gold form `Q_a(v) = Tr(v ⊗ v^(2^a))` is a composite of game operations on a
//! position's nimber value. The first two sections check that against the
//! algebraic product where the mex recurrence is tractable; the last reads the
//! Arf invariant of each form and compares its rank with `m - gcd(2a, m)`.
//!
//! `Q_a` is a derived form here, not one position's Grundy value.
//! `ogdoad::games::WittFifoArena` is the construction that realizes a quadratic
//! refinement as the Grundy value of a single position.

#[path = "common/mod.rs"]
mod common;

use common::{gold, polar};
use ogdoad::clifford::Metric;
use ogdoad::forms::{arf_nimber, gold_form};
use ogdoad::games::nim_mul_mex;
use ogdoad::scalar::{nim_mul, Nimber};

/// `Q_a(v)` over `F_(2^m)` using only literal Turning-Corners products and XOR.
fn gold_by_play(v: u128, a: usize, m: usize) -> u128 {
    let square = |z: u128| nim_mul_mex(z, z);
    let frobenius = (0..a).fold(v, |g, _| square(g));
    let mut term = nim_mul_mex(v, frobenius);
    let mut trace = term;
    for _ in 1..m {
        term = square(term);
        trace ^= term;
    }
    trace
}

/// The Gram data of `Q_a` in the bit basis `e_i = 2^i`, evaluated pointwise.
fn trace_form(m: usize, a: usize) -> Metric<Nimber> {
    let (field, twist) = (m as u128, a as u128);
    let q = (0..m).map(|i| Nimber(gold(1 << i, twist, field))).collect();
    let b = (0..m)
        .flat_map(|i| (i + 1..m).map(move |j| (i, j)))
        .filter(|&(i, j)| polar(1 << i, 1 << j, twist, field) == 1)
        .map(|pair| (pair, Nimber(1)));
    Metric::new(q, b)
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn main() {
    println!("── the bridge: Turning Corners is the nim-product ──");
    let bridge = (0..24).all(|x| (0..24).all(|y| nim_mul_mex(x, y) == nim_mul(x, y)));
    println!("  mex product == algebraic product for x, y < 24: {bridge}");
    assert!(bridge);

    println!("\n── the Gold form from literal game products ──");
    for m in [2usize, 4] {
        for a in 1..=m.ilog2() as usize {
            let agrees =
                (0..1u128 << m).all(|v| gold_by_play(v, a, m) == gold(v, a as u128, m as u128));
            println!("  F_2^{m}, a = {a}: {agrees}");
            assert!(agrees);
        }
    }

    println!("\n── Arf invariants of Q_a(x) = Tr(x^(1+2^a)) ──");
    println!("  field   a          Q  Arf  type  rank  radical");
    for k in 1..=5usize {
        let m = 1 << k;
        for a in 1..=k {
            let metric = trace_form(m, a);
            assert_eq!(
                metric,
                gold_form(m, a),
                "library Gold form, m = {m}, a = {a}"
            );
            let arf = arf_nimber(&metric).expect("a Gold form is an F_2 quadratic form");
            println!(
                "  F_2^{m:<3} {a:>2} {:>10}  {:>3}  {:>4}  {:>4}  {:>7}",
                format!("Tr(x^{})", 1 + (1 << a)),
                arf.arf,
                arf.o_type(),
                arf.rank,
                arf.radical_dim
            );
            assert_eq!(arf.radical_dim, gcd(2 * a, m));
            assert_eq!(arf.rank, m - gcd(2 * a, m));
        }
    }
    println!("  every rank is m - gcd(2a, m)");
}
