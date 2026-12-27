//! Does Norton multiplication descend to the temperature filtration? Run with:
//!   cargo run --release --example norton_descent
//!
//! Two games agree at layer `τ` of the graded quotient `gr = ⊕ F_(≤τ)/F_(<τ)`
//! when their difference is colder than `τ`. This example takes a compact
//! catalogue of short games and checks the three parts of the answer in
//! `writeups/thermo_newton.tex`:
//!
//! 1. a nonnumeric unit does not descend: `up` separates `*` from `* + 1`;
//! 2. every positive dyadic unit does, through an exact affine regrading
//!    `τ ↦ sτ + c` of the temperature;
//! 3. those regradings do not compose to a multiplicative scalar action: the
//!    composition defect is nonnegative and usually positive.

use ogdoad::games::{
    atomic_weight_int, mean_value, norton_multiply, numeric_norton_mean_temperature,
    numeric_norton_regrade, overheat, temperature, Game,
};
use ogdoad::scalar::{Rational, Scalar, Surreal};
use std::collections::HashSet;

fn r(num: i128, den: i128) -> Rational {
    Rational::new(num, den)
}

fn number(value: &Rational) -> Game {
    Game::from_surreal(&Surreal::from_rational(value.clone())).expect("a dyadic number")
}

fn temp(game: &Game) -> Rational {
    temperature(game).expect("a short game has a temperature")
}

fn difference(g: &Game, h: &Game) -> Game {
    g.add(&h.neg())
}

/// The all-small and hot base games, each shifted by a few numbers, up to equality.
fn catalogue() -> Vec<Game> {
    let (star, up) = (Game::star(), Game::up());
    let down = up.neg();
    let base = [
        star.clone(),
        Game::nim_heap(2),
        up.clone(),
        down.clone(),
        up.add(&star),
        down.add(&star),
        Game::switch(1, -1),
    ];
    let shifts = [r(-1, 1), r(-1, 2), r(0, 1), r(1, 2), r(1, 1)];
    let mut seen = HashSet::new();
    base.iter()
        .flat_map(|game| shifts.iter().map(|shift| game.add(&number(shift))))
        .filter(|game| seen.insert(game.canonical_string()))
        .collect()
}

/// A positive dyadic unit with its affine regrading `τ ↦ scale·τ + shift`.
struct Unit {
    game: Game,
    scale: Rational,
    shift: Rational,
}

fn positive_units() -> Vec<Unit> {
    [r(1, 4), r(1, 2), r(3, 4), r(1, 1), r(3, 2), r(2, 1)]
        .into_iter()
        .map(|value| {
            let game = number(&value);
            let (scale, shift) = numeric_norton_regrade(&game).expect("a positive number");
            assert_eq!(scale, value);
            Unit { game, scale, shift }
        })
        .collect()
}

/// `up` multiplies the hidden cold integer in `* + 1`, so the products of two
/// games that agree at layer 0 stop agreeing there.
fn nonnumeric_unit_fails() {
    let (g, unit) = (Game::star(), Game::up());
    let h = g.add(&Game::integer(1));
    assert!(
        temp(&difference(&g, &h)) < r(0, 1),
        "* and *+1 agree at layer 0"
    );
    for (name, p, q, weight) in [
        (
            "norton",
            norton_multiply(&g, &unit),
            norton_multiply(&h, &unit),
            -1,
        ),
        (
            "overheat from 0",
            overheat(&g, &unit, &Game::zero()),
            overheat(&h, &unit, &Game::zero()),
            -2,
        ),
    ] {
        let (p, q) = (p.expect("up is positive"), q.expect("up is positive"));
        let gap = difference(&p, &q);
        println!(
            "  {name:<15}  output temperatures {}, {}; difference: temperature {}, atomic weight {weight}",
            temp(&p),
            temp(&q),
            temp(&gap)
        );
        assert_eq!((temp(&p), temp(&q)), (r(0, 1), r(0, 1)));
        assert_eq!(temp(&gap), r(0, 1), "the outputs differ at layer 0");
        assert_eq!(atomic_weight_int(&gap), Some(weight));
    }
}

/// The predicted mean and temperature of `G.U` match the constructed product.
fn thermic_law(games: &[Game], units: &[Unit]) -> usize {
    for game in games {
        for unit in units {
            let product = norton_multiply(game, &unit.game).expect("a positive unit");
            let predicted =
                numeric_norton_mean_temperature(game, &unit.game).expect("a numeric unit");
            let actual = (mean_value(&product).expect("a short game"), temp(&product));
            assert_eq!(actual, predicted, "{} . {}", game, unit.game);
        }
    }
    games.len() * units.len()
}

/// Pairs that agree at layer `τ` keep agreeing at layer `scale·τ + shift`.
fn numeric_units_descend(units: &[Unit]) -> usize {
    let layers = [
        (r(0, 1), Game::star()),
        (r(0, 1), Game::up()),
        (r(1, 1), Game::switch(1, -1)),
        (r(2, 1), Game::switch(3, -1)),
    ];
    let mut checked = 0;
    for (tau, g) in &layers {
        let h = g.add(&number(&r(1, 2)));
        assert!(temp(&difference(g, &h)) < *tau);
        for unit in units {
            let target = unit.scale.mul(tau).add(&unit.shift);
            let shift = number(&unit.shift);
            for (p, q) in [
                (
                    norton_multiply(g, &unit.game),
                    norton_multiply(&h, &unit.game),
                ),
                (
                    overheat(g, &unit.game, &shift),
                    overheat(&h, &unit.game, &shift),
                ),
            ] {
                let (p, q) = (p.expect("a positive unit"), q.expect("a positive unit"));
                assert!(temp(&p) <= target && temp(&q) <= target);
                assert!(temp(&difference(&p, &q)) < target);
                checked += 1;
            }
        }
    }
    checked
}

/// Shift of `A_second ∘ A_first` minus the shift of `A_(first·second)`, where
/// the option mesh of a dyadic `x` is `1 / denominator(x)`.
fn composition_defect(first: &Rational, second: &Rational) -> Rational {
    let mesh = |x: &Rational| r(1, x.denom());
    second
        .mul(&r(1, 1).sub(&mesh(first)))
        .sub(&mesh(second))
        .add(&mesh(&first.mul(second)))
}

/// The parity and mesh classification of the pairs with zero defect.
fn composes_exactly(first: &Rational, second: &Rational) -> bool {
    if first.denom() > 1 {
        second.numer() == 1
    } else {
        first.numer() % 2 == 1 || second.denom() == 1
    }
}

/// Exhaust the classification on a grid of dyadics, then read selected defects
/// off actual products. Returns the pairs checked and the positive defects.
fn composition_defects() -> (usize, usize) {
    let mut values: Vec<Rational> = (0..5)
        .flat_map(|k| (1..=16).map(move |n| r(n, 1 << k)))
        .collect();
    values.sort();
    values.dedup();
    let mut positive = 0;
    for first in &values {
        for second in &values {
            let defect = composition_defect(first, second);
            assert!(defect >= r(0, 1), "{first}, {second}");
            assert_eq!(defect.is_zero(), composes_exactly(first, second));
            positive += usize::from(!defect.is_zero());
        }
    }

    let star = Game::star();
    for (first, second) in [
        (r(1, 2), r(2, 1)),
        (r(2, 1), r(1, 2)),
        (r(3, 1), r(1, 2)),
        (r(1, 2), r(1, 4)),
        (r(3, 2), r(3, 2)),
    ] {
        let times =
            |g: &Game, x: &Rational| norton_multiply(g, &number(x)).expect("a positive unit");
        let composite = times(&times(&star, &first), &second);
        let direct = times(&star, &first.mul(&second));
        let defect = temp(&composite).sub(&temp(&direct));
        println!("  * by {first} then {second}: defect {defect}");
        assert_eq!(defect, composition_defect(&first, &second));
    }
    (values.len() * values.len(), positive)
}

fn main() {
    println!("── the unit `up` does not descend ──");
    nonnumeric_unit_fails();

    println!("\n── positive numeric units descend ──");
    let (games, units) = (catalogue(), positive_units());
    for unit in &units {
        println!(
            "  {:>3}:  τ ↦ {}·τ + {}",
            unit.scale, unit.scale, unit.shift
        );
    }
    println!(
        "  mean and temperature law: {} products of {} games by {} units",
        thermic_law(&games, &units),
        games.len(),
        units.len()
    );
    println!("  layer checks: {}", numeric_units_descend(&units));

    println!("\n── but the regradings do not compose ──");
    let (pairs, positive) = composition_defects();
    println!("  {pairs} dyadic pairs, no negative defect, {positive} positive");
}
