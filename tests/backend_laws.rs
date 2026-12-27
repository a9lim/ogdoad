//! The Clifford, divided-power, linear-map, and conformal laws on every family
//! of scalar backend.
//!
//! `clifford_axioms.rs` fuzzes the product over `Nimber` and `Rational`. This
//! suite fixes one small set of laws and runs it over each coefficient world,
//! so a backend whose `Scalar` implementation breaks the generic engine fails
//! here by name. Capped-precision worlds are included: the coefficients below
//! are small enough that every identity holds exactly at the stated precision.

use ogdoad::clifford::{
    apply_outermorphism, determinant, trace, Cga, CliffordAlgebra, DividedPowerAlgebra, LinearMap,
    Metric,
};
use ogdoad::scalar::{
    Adele, Fp, Fpn, Gauss, Integer, Laurent, Nimber, Omnific, Ordinal, Poly, Qp, Qq, Ramified,
    Rational, RationalFunction, Scalar, Surcomplex, Surreal, WittVec, Zp,
};

fn two<S: Scalar>() -> S {
    S::one().add(&S::one())
}

fn clifford_laws<S: Scalar>() {
    let one = S::one();
    let alg = CliffordAlgebra::new(3, Metric::diagonal(vec![one.clone(); 3]));
    let (e0, e1, e2) = (alg.e(0), alg.e(1), alg.e(2));
    let unit = alg.scalar(one.clone());

    for g in [&e0, &e1, &e2] {
        assert_eq!(alg.mul(g, g), unit, "a generator squares to q");
        assert!(alg.wedge(g, g).is_zero());
        assert_eq!(alg.mul(&unit, g), *g);
        assert!(alg.add(g, &-g.clone()).is_zero());
    }
    // Orthogonal generators anticommute. In characteristic two the sign is
    // invisible, so the same identity says that they commute.
    let e01 = alg.mul(&e0, &e1);
    assert!(alg.add(&e01, &alg.mul(&e1, &e0)).is_zero());
    assert_eq!(e01, alg.wedge(&e0, &e1));
    assert_eq!(alg.pseudoscalar(), alg.wedge(&e01, &e2));

    let (u, v, w) = (alg.add(&e0, &e1), alg.add(&e1, &unit), alg.add(&e2, &e01));
    let uv = alg.mul(&u, &v);
    assert_eq!(alg.mul(&uv, &w), alg.mul(&u, &alg.mul(&v, &w)));
    assert_eq!(
        alg.mul(&u, &alg.add(&v, &w)),
        alg.add(&uv, &alg.mul(&u, &w))
    );
    assert_eq!(
        alg.reverse(&uv),
        alg.mul(&alg.reverse(&v), &alg.reverse(&u))
    );
    assert_eq!(
        alg.grade_involution(&uv),
        alg.mul(&alg.grade_involution(&u), &alg.grade_involution(&v))
    );
}

/// `q` and `b` stay independent: the squares are `q` and the anticommutator is `b`.
fn polar_laws<S: Scalar>() {
    let one = S::one();
    let metric = Metric::new(vec![one.clone(), two()], [((0, 1), one.clone())]);
    let alg = CliffordAlgebra::new(2, metric);
    let (e0, e1) = (alg.e(0), alg.e(1));
    assert_eq!(alg.mul(&e0, &e0), alg.scalar(one.clone()));
    assert_eq!(alg.mul(&e1, &e1), alg.scalar(two()));
    assert_eq!(
        alg.add(&alg.mul(&e0, &e1), &alg.mul(&e1, &e0)),
        alg.scalar(one)
    );
}

fn divided_power_laws<S: Scalar>() {
    let gamma = DividedPowerAlgebra::new(1);
    let power = |k| gamma.divided_power::<S>(0, k);
    let three = two::<S>().add(&S::one());
    assert_eq!(
        gamma.mul(&power(1), &power(1)),
        gamma.scalar_mul(&two(), &power(2))
    );
    assert_eq!(
        gamma.mul(&power(1), &power(2)),
        gamma.scalar_mul(&three, &power(3))
    );
    assert_eq!(gamma.mul(&gamma.one(), &power(1)), power(1));
    assert_eq!(gamma.counit(&gamma.one::<S>()), S::one());
    assert!(gamma.counit(&power(1)).is_zero());
}

fn linear_map_laws<S: Scalar>() {
    let (zero, one) = (S::zero(), S::one());
    let alg = CliffordAlgebra::new(2, Metric::diagonal(vec![one.clone(); 2]));
    let diagonal = LinearMap::from_columns(vec![
        vec![one.clone(), zero.clone()],
        vec![zero.clone(), two()],
    ]);
    let shear = LinearMap::from_columns(vec![
        vec![one.clone(), zero],
        vec![one.clone(), one.clone()],
    ]);
    assert_eq!(determinant(&alg, &LinearMap::identity(2)), one);
    assert_eq!(determinant(&alg, &shear), one);
    assert_eq!(determinant(&alg, &diagonal), two());
    assert_eq!(determinant(&alg, &diagonal.compose(&shear)), two());
    assert_eq!(trace(&alg, &diagonal), one.add(&two()));
    assert_eq!(
        apply_outermorphism(&alg, &diagonal, &alg.e(1)),
        alg.scalar_mul(&two(), &alg.e(1))
    );
}

/// Points embed as null vectors with `<up(a), up(b)> = -|a - b|^2 / 2`.
fn conformal_laws<S: Scalar>() {
    let (zero, one) = (S::zero(), S::one());
    let half = two::<S>().inv().expect("a conformal backend has one half");
    let cga = Cga::<S>::new(2);
    let origin = cga.up(&[zero.clone(), zero.clone()]);
    let east = cga.up(&[one, zero]);
    assert_eq!(cga.alg().dim(), 4);
    assert!(cga.inner(&origin, &origin).is_zero());
    assert!(cga.inner(&east, &east).is_zero());
    assert_eq!(cga.inner(&origin, &east), half.neg());
}

macro_rules! backend_laws {
    ($($name:ident: $world:ty),* $(,)?) => {$(
        #[test]
        fn $name() {
            clifford_laws::<$world>();
            polar_laws::<$world>();
            divided_power_laws::<$world>();
            linear_map_laws::<$world>();
        }
    )*};
}

macro_rules! conformal_backends {
    ($($name:ident: $world:ty),* $(,)?) => {$(
        #[test]
        fn $name() {
            conformal_laws::<$world>();
        }
    )*};
}

backend_laws! {
    integer: Integer,
    rational: Rational,
    surreal: Surreal,
    surcomplex: Surcomplex<Surreal>,
    omnific: Omnific,
    nimber: Nimber,
    ordinal: Ordinal,
    f2: Fp<2>,
    f3: Fp<3>,
    f13: Fp<13>,
    f8: Fpn<2, 3>,
    f16: Fpn<2, 4>,
    f9: Fpn<3, 2>,
    f25: Fpn<5, 2>,
    zmod_2_4: Zp<2, 4>,
    zmod_5_4: Zp<5, 4>,
    witt_f4: WittVec<2, 4, 2>,
    witt_f27: WittVec<3, 4, 3>,
    q2: Qp<2, 4>,
    q5: Qp<5, 4>,
    q4: Qq<2, 4, 2>,
    q9: Qq<3, 4, 2>,
    laurent_rational: Laurent<Rational, 6>,
    laurent_f5: Laurent<Fp<5>, 6>,
    laurent_f9: Laurent<Fpn<3, 2>, 6>,
    ramified_q2_cubic: Ramified<Qp<2, 4>, 3>,
    ramified_q5_quadratic: Ramified<Qp<5, 4>, 2>,
    gauss_q2: Gauss<Qp<2, 4>>,
    gauss_q5: Gauss<Qp<5, 4>>,
    polynomial_integer: Poly<Integer>,
    polynomial_f2: Poly<Fp<2>>,
    polynomial_nimber: Poly<Nimber>,
    function_field_f5: RationalFunction<Fp<5>>,
    function_field_nimber: RationalFunction<Nimber>,
    adele: Adele,
}

conformal_backends! {
    conformal_rational: Rational,
    conformal_surreal: Surreal,
    conformal_surcomplex: Surcomplex<Surreal>,
    conformal_q2: Qp<2, 4>,
    conformal_q5: Qp<5, 4>,
    conformal_q9: Qq<3, 4, 2>,
    conformal_laurent_rational: Laurent<Rational, 6>,
    conformal_ramified_q5: Ramified<Qp<5, 4>, 2>,
    conformal_gauss_q5: Gauss<Qp<5, 4>>,
    conformal_adele: Adele,
}
