//! A quick tour of ogdoad's verified core. Run with:
//!   cargo run --example tour

use ogdoad::clifford::{spinor_rep, Cga, CliffordAlgebra, Metric};
use ogdoad::forms::{
    a_n, arf_nimber, classify_surreal, coxeter_number, dickson_matrix, dickson_of_versor, e_8,
    extended_hamming_code, isotropy_over_adeles, mass_even_unimodular,
    try_hilbert_reciprocity_product, WittClass, LEECH_AUT_ORDER,
};
use ogdoad::games::{
    lexicode, loopy_nim_values, misere_nim_p_predicted, nim_mul_mex, octal_misere_quotient,
    outcomes, thermograph, Color, Game, GameClifford, GameExterior, GameRelation, Hackenbush,
    LoopyNimber, LoopyValue,
};
use ogdoad::scalar::{
    nim_mul, nim_solve_artin_schreier, nim_sqrt, nim_trace, Integer, Nimber, Ordinal, Rational,
    Scalar, Surcomplex, Surreal,
};
use std::collections::BTreeMap;

fn rule(title: &str) {
    println!("\n── {title} ──");
}

fn main() {
    rule("nimbers On₂ — char 2, the non-commutative Clifford case");
    // b[(0,1)] = *1  ⇒  e0 e1 + e1 e0 = *1 ≠ 0  ⇒  non-commutative
    let mut b = BTreeMap::new();
    b.insert((0usize, 1usize), Nimber(1));
    let alg = CliffordAlgebra::new(2, Metric::new(vec![Nimber(2), Nimber(3)], b));
    let (e0, e1) = (alg.e(0), alg.e(1));
    println!("  e0 e1      = {}", alg.mul(&e0, &e1).display());
    println!("  e1 e0      = {}", alg.mul(&e1, &e0).display());
    println!(
        "  {{e0,e1}}   = {}   (the anticommutator b[(0,1)] = *1)",
        alg.add(&alg.mul(&e0, &e1), &alg.mul(&e1, &e0)).display()
    );
    println!(
        "  e0²        = {}   (a nimber square, not ±1)",
        alg.mul(&e0, &e0).display()
    );

    rule("Grassmann — fully null metric, nilpotent generators");
    let g = CliffordAlgebra::new(3, Metric::<Rational>::grassmann(3));
    println!("  e0²        = {}", g.mul(&g.e(0), &g.e(0)).display());
    println!("  e0 e1      = {}", g.mul(&g.e(0), &g.e(1)).display());
    println!(
        "  e1 e0      = {}   (antisymmetric)",
        g.mul(&g.e(1), &g.e(0)).display()
    );

    rule("surreals — a Clifford metric with NO finite entries");
    // e0² = ω (infinite), e1² = ε = ω⁻¹ (infinitesimal), orthogonal.
    let s = CliffordAlgebra::new(
        2,
        Metric::diagonal(vec![Surreal::omega(), Surreal::epsilon()]),
    );
    let e0e1 = s.mul(&s.e(0), &s.e(1));
    println!("  e0²        = {}", s.mul(&s.e(0), &s.e(0)).display());
    println!("  e1²        = {}", s.mul(&s.e(1), &s.e(1)).display());
    println!(
        "  (e0 e1)²   = {}   (= -(ω·ε) = -1, a unit bivector)",
        s.mul(&e0e1, &e0e1).display()
    );

    rule("surreal arithmetic — recursive exponents");
    let w = Surreal::omega();
    println!("  ω·ε        = {:?}", w.mul(&Surreal::epsilon()));
    println!(
        "  (ω+1)(ω-1) = {:?}",
        w.add(&Surreal::from_int(1))
            .mul(&w.sub(&Surreal::from_int(1)))
    );
    println!("  √ω squared = {:?}", {
        let r = Surreal::omega_pow(Surreal::from_rational(Rational::new(1, 2)));
        r.mul(&r)
    });
    println!("  ω^ω        = {:?}", Surreal::omega_pow(Surreal::omega()));

    rule("surcomplex — why it only works over the surreals");
    type NC = Surcomplex<Nimber>;
    let one_plus_i = NC::new(Nimber(1), Nimber(1));
    println!(
        "  over On₂:  i²        = {:?}   (= -1 = 1 in char 2)",
        NC::i().mul(&NC::i())
    );
    println!(
        "  over On₂:  (1+i)²    = {:?}   (nonzero nilpotent ⇒ not a field)",
        one_plus_i.mul(&one_plus_i)
    );
    type SC = Surcomplex<Surreal>;
    let z = SC::new(Surreal::omega(), Surreal::from_int(1)); // ω + i
    println!(
        "  over No:   (ω+i)(ω-i) = {:?}   (= ω²+1, a genuine norm)",
        z.mul(&z.conj())
    );

    rule("char-0 classifier — Cl(p,q) as a matrix algebra (companion to Arf)");
    let cl = |qs: &[i128]| {
        let q = qs.iter().map(|&x| Surreal::from_int(x)).collect();
        classify_surreal(&Metric::diagonal(q)).unwrap().display()
    };
    println!("  Cl(0,2) = {}   (the quaternions)", cl(&[-1, -1]));
    println!("  Cl(1,3) = {}   (spacetime)", cl(&[1, -1, -1, -1]));
    println!("  Cl(3,1) = {}   (≠ Cl(1,3)!)", cl(&[1, 1, 1, -1]));
    println!("  Cl(4,1) = {}   (conformal GA)", cl(&[1, 1, 1, 1, -1]));

    rule("even subalgebra + graded tensor product");
    let cl30 = CliffordAlgebra::new(3, Metric::diagonal(vec![Surreal::from_int(1); 3]));
    let even = cl30.even_subalgebra().unwrap();
    println!(
        "  Cl(3,0)⁰         = {}   (≅ Cl(0,2))",
        classify_surreal(even.metric()).unwrap().display()
    );
    let l = CliffordAlgebra::new(1, Metric::diagonal(vec![Surreal::from_int(1)]));
    let r = CliffordAlgebra::new(1, Metric::diagonal(vec![Surreal::from_int(-1)]));
    let t = l.graded_tensor(&r);
    println!(
        "  Cl(1,0) ⊗̂ Cl(0,1) = {}   (≅ Cl(1,1))",
        classify_surreal(t.metric()).unwrap().display()
    );

    rule("general bilinear form — the in-order contraction `a` deforms the product");
    let mut a = BTreeMap::new();
    a.insert((0usize, 1usize), Surreal::from_int(5));
    let d = CliffordAlgebra::new(
        2,
        Metric::general(vec![Surreal::from_int(1); 2], BTreeMap::new(), a),
    );
    let e0e1 = d.mul(&d.e(0), &d.e(1));
    let e1e0 = d.mul(&d.e(1), &d.e(0));
    println!("  e0 e1 = {}   (= e0∧e1 + 5)", e0e1.display());
    println!(
        "  reverse(e0 e1) = {}   (= e1 e0 through the gauge: {})",
        d.reverse(&e0e1).display(),
        e1e0.display()
    );
    println!(
        "  spinor basis dim through the a-gauge = {}",
        spinor_rep(&d).unwrap().basis().len()
    );

    rule("Artin–Schreier ↔ Arf — one field trace, two roles");
    println!(
        "  √*2 = *{}   (since (√*2)² = *{})",
        nim_sqrt(2),
        nim_mul_sq(nim_sqrt(2))
    );
    for c in 0u128..4 {
        let tr = nim_trace(c, 2);
        match nim_solve_artin_schreier(c, 2) {
            Some(y) => println!("  y²+y=*{c} in F₄: Tr=*{tr} ⇒ y=*{y}"),
            None => println!("  y²+y=*{c} in F₄: Tr=*{tr} ⇒ no solution"),
        }
    }

    rule("Witt group (ℤ/2) + Dickson invariant (the char-2 determinant)");
    let mut b = BTreeMap::new();
    b.insert((0usize, 1usize), Nimber(1));
    let aplane = Metric::new(vec![Nimber(1), Nimber(1)], b);
    let wa = WittClass::try_from_metric(&aplane).expect("anisotropic plane is nonsingular");
    println!(
        "  w(A) = {} ;  w(A)+w(A) = {}",
        wa.display(),
        wa.try_add(&wa).expect("same finite char-2 field").display()
    );
    println!(
        "  Dickson(swap) = {}   (reflection)",
        dickson_matrix(&[vec![0, 1], vec![1, 0]])
    );
    let nb = CliffordAlgebra::new(2, aplane);
    let rotor = nb.mul(&nb.e(0), &nb.e(1));
    println!(
        "  Dickson(versor e0e1) = {:?}   (a rotor ⇒ SO)",
        dickson_of_versor(&nb, &rotor)
    );

    rule("exterior algebra of the GAME group — lives where Clifford can't");
    let ext = GameExterior::new(vec![Game::star(), Game::up()]);
    println!(
        "  generators ⋆,↑ are numbers? {} {}",
        ext.game(0).is_number(),
        ext.game(1).is_number()
    );
    let g0g1 = ext.wedge(&ext.generator(0), &ext.generator(1));
    println!(
        "  g0 ∧ g1 = {}   (nonzero grade-2, with game relations imposed)",
        g0g1.display()
    );
    println!(
        "  2·(g0 ∧ g1) = 0 ? {}   (the relation 2⋆=0 propagates)",
        ext.is_zero(&ext.scalar_mul(2, &g0g1))
    );
    let two_g0 = ext.algebra().scalar_mul(&Integer(2), &ext.generator(0));
    println!(
        "  value(2·g0) = ⋆+⋆ = 0 ? {}",
        ext.value_of_grade1(&two_g0).eq(&Game::zero())
    );

    let checked = GameClifford::with_quadratic_data(
        vec![Game::star(), Game::up()],
        vec![GameRelation::new(vec![2, 0])],
        vec![0, 5],
        BTreeMap::new(),
    )
    .expect("2⋆=0 is compatible only after Q(⋆) and pairings with ⋆ vanish");
    let c0c1 = checked.mul(&checked.generator(0), &checked.generator(1));
    println!(
        "  checked Clifford: ↑² = {}, 2·(⋆↑)=0 ? {}",
        checked
            .mul(&checked.generator(1), &checked.generator(1))
            .display(),
        checked.is_zero(&checked.scalar_mul(2, &c0c1))
    );

    rule("versors — reflections and rotations in Cl(3,0)");
    let e = CliffordAlgebra::new(3, Metric::diagonal(vec![Rational::from_int(1); 3]));
    let vector = e.add(
        &e.scalar_mul(&Rational::from_int(3), &e.e(0)),
        &e.scalar_mul(&Rational::from_int(4), &e.e(1)),
    );
    let rotor = e.mul(&e.e(0), &e.e(1));
    println!("  x                 = {vector}");
    println!(
        "  e1 reflects x to    {}",
        e.reflect(&e.e(1), &vector).unwrap()
    );
    println!(
        "  e0 e1 rotates x to  {}",
        e.sandwich(&rotor, &vector).unwrap()
    );
    println!(
        "  invariants of e0 e1: {}",
        e.classify_versor(&rotor).unwrap()
    );
    println!("  dual(e0)          = {}", e.dual(&e.e(0)).unwrap());

    rule("conformal GA over the surreals — exact infinite and infinitesimal radii");
    let cga = Cga::<Surreal>::new(2);
    let far = cga.up(&[Surreal::omega(), Surreal::zero()]);
    let eps = Surreal::epsilon();
    let sphere = cga.sphere(&[Surreal::zero(), Surreal::zero()], &eps.mul(&eps));
    let at = |x: Surreal| cga.inner(&cga.up(&[x, Surreal::zero()]), &sphere);
    println!(
        "  up(ω, 0) is null:            {}",
        cga.inner(&far, &far).is_zero()
    );
    println!(
        "  the ε-sphere contains ε:     {}",
        at(eps.clone()).is_zero()
    );
    println!(
        "  the ε-sphere contains 2ε:    {}",
        at(eps.add(&eps)).is_zero()
    );

    rule("Arf invariant — the char-2 classifier");
    let plane = |q0, q1| {
        let metric = Metric::new(vec![Nimber(q0), Nimber(q1)], [((0, 1), Nimber(1))]);
        arf_nimber(&metric).unwrap()
    };
    println!("  x0·x1             : {}", plane(0, 0));
    println!("  x0² + x0·x1 + x1² : {}", plane(1, 1));

    rule("ordinal nimbers On₂ — the char-2 mirror of the surreals");
    let w = Ordinal::omega();
    let square = w.nim_mul(&w).unwrap();
    println!("  ω ⊕ ω     = {}", w.nim_add(&w));
    println!("  ω ⊗ ω     = {square}");
    println!(
        "  ω ⊗ ω ⊗ ω = {}   (Conway: ω is a cube root of 2)",
        square.nim_mul(&w).unwrap()
    );

    rule("local–global — Hasse–Minkowski and Hilbert reciprocity over ℚ");
    for form in [[1, 1, 1], [1, 1, -2], [1, 1, -3]] {
        let isotropy = isotropy_over_adeles(&form).unwrap();
        println!("  {form:?}: isotropic over ℚ? {}", isotropy.is_global());
    }
    println!(
        "  ∏_v (-1,-1)_v = {:+}",
        try_hilbert_reciprocity_product(-1, -1).unwrap()
    );

    rule("integral lattices and codes");
    let (a2, e8) = (a_n(2).unwrap(), e_8());
    println!(
        "  A₂: determinant {}, minimum {}, kissing number {}, Coxeter number {}",
        a2.determinant(),
        a2.minimum().unwrap(),
        a2.kissing_number().unwrap(),
        coxeter_number(&a2).unwrap()
    );
    println!(
        "  E₈: even {}, unimodular {}, |Aut| = {}",
        e8.is_even(),
        e8.is_unimodular(),
        e8.automorphism_group_order().unwrap()
    );
    println!("  θ(E₈) = {:?}…", e8.theta_series(3).unwrap());
    let from_code = extended_hamming_code().construction_a().unwrap();
    println!(
        "  Construction A on the [8,4,4] code: kissing number {}",
        from_code.kissing_number().unwrap()
    );
    let (num, den) = mass_even_unimodular(8).unwrap();
    println!("  mass of the rank-8 even unimodular genus = {num}/{den};  |Aut(Leech)| = {LEECH_AUT_ORDER}");

    rule("thermography — temperature, mean value, stops");
    for (name, game) in [
        ("{1|-1}", Game::switch(1, -1)),
        ("{3|-1}", Game::switch(3, -1)),
        ("⋆", Game::star()),
        ("↑", Game::up()),
    ] {
        let th = thermograph(&game).unwrap();
        println!(
            "  {name:<7} temperature {}, mean {}, stops ({}, {})",
            th.temperature,
            th.mean(),
            th.left_stop(),
            th.right_stop()
        );
    }

    rule("Hackenbush — one structure, three value worlds");
    let (blue, red, green) = (Color::Blue, Color::Red, Color::Green);
    println!(
        "  blue-blue-blue = {}",
        Hackenbush::string(&[blue; 3]).value().unwrap()
    );
    println!(
        "  blue-red       = {}",
        Hackenbush::string(&[blue, red]).value().unwrap()
    );
    println!(
        "  green-green    = *{}",
        Hackenbush::string(&[green; 2]).grundy().unwrap()
    );
    let triangle = Hackenbush::new(vec![(0, 1, green), (1, 2, green), (2, 0, green)]);
    println!(
        "  green triangle = *{}   (fusion)",
        triangle.grundy().unwrap()
    );

    rule("coin turning — the nim product as a game");
    println!(
        "  Turning Corners at (2,4) = {},  2 ⊗ 4 = {}",
        nim_mul_mex(2, 4),
        nim_mul(2, 4)
    );
    let code = lexicode(7, 3).unwrap();
    println!(
        "  lexicode L(7,3) has weight enumerator {:?}",
        code.weight_enumerator()
    );

    rule("loopy and misère play");
    let succ = [vec![1], vec![0], vec![3], vec![]];
    println!(
        "  outcomes of a graph with a 2-cycle: {:?}",
        outcomes(&succ)
    );
    let values = [
        LoopyNimber::Side,
        LoopyNimber::Side,
        LoopyNimber::Value(1),
        LoopyNimber::Value(0),
    ];
    assert!(loopy_nim_values(&succ).unwrap() == values);
    println!("  its loopy nim-values:               {values:?}");
    println!(
        "  on + off = {}",
        LoopyValue::On.add(&LoopyValue::Off).unwrap()
    );
    println!(
        "  misère Nim [1,1,1] is a P-position: {}",
        misere_nim_p_predicted(&[1, 1, 1])
    );
    println!(
        "  misère quotient of 0.333: {}",
        octal_misere_quotient(&[3, 3, 3], 3, 3, 3).unwrap()
    );
}

/// (helper) nim-square, for the tour's √ check.
fn nim_mul_sq(x: u128) -> u128 {
    ogdoad::scalar::nim_square(x)
}
