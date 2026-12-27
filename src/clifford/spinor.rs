//! Concrete spinor modules: left ideals and the matrices that realize Clifford
//! generators as operators on column spinors.
//!
//! The char-0 classifier (`forms::char0`) *names* the real-table matrix algebra
//! `Cl(p,q) ≅ M_d(K)` on its exact-square subdomain; this module builds concrete
//! operator matrices. In characteristic 0 it searches for an idempotent `f` as a
//! product of commuting "halves" `½(1 + w)` with `w² = +1`. In characteristic 2
//! there is no `½`; the nimber path instead looks for honest blade idempotents
//! such as the hyperbolic-plane projector `e_i e_j`, and otherwise keeps the
//! complete left-regular representation. In both cases it takes the left ideal
//! `S = Cl·f`, picks a basis, and reads off the matrix of left multiplication by
//! each generator on that basis. Those matrices satisfy the Clifford relations
//! `Mᵢ² = qᵢ·I`, `MᵢMⱼ + MⱼMᵢ = bᵢⱼ·I` automatically. When an idempotent search
//! reaches a smaller left ideal, the representation records it; otherwise the
//! constructor keeps the complete left-regular representation rather than
//! returning an incomplete guess.
//!
//! ## Scope
//!
//! Nondegenerate characteristic-0 metrics, and nonsingular characteristic-2
//! metrics over field-like scalar backends such as `Nimber`. In characteristic
//! 0, an orthogonal metric is represented directly; a symmetric nonorthogonal
//! metric is first diagonalized by a tracked congruence, the spinor ideal is
//! built in that orthogonal basis, and the generator matrices are pulled back to
//! the original generators. A general-bilinear characteristic-0 metric is first
//! transported through the antisymmetric `a`-gauge to the ordinary `(q, b)`
//! metric, then its idempotent and basis are transported back to the original
//! wedge coordinates. In characteristic 2, nonsingularity means the polar form
//! `b` has full rank, so null-square hyperbolic generators are allowed; the
//! general-bilinear `a` boundary remains explicit. Degenerate, odd-positive-
//! characteristic, non-field-pivot, unsupported characteristic-2 `a`, or
//! non-enumerable explicit dimensions return `None`.

use crate::clifford::MAX_BASIS_DIM;
use crate::clifford::{CliffordAlgebra, Metric, Multivector};
use crate::linalg::field::inverse_matrix;
use crate::scalar::Scalar;

/// Explicit spinor matrices grow exponentially (`basis_dim²` entries per
/// generator), so this constructor is intentionally capped instead of pretending
/// a 128-generator representation is materializable.
const MAX_EXPLICIT_SPINOR_DIM: usize = 10;

/// Owned [`SpinorRep`] storage returned by [`SpinorRep::into_parts`].
pub type SpinorRepParts<S> = (
    Multivector<S>,
    Vec<Multivector<S>>,
    Vec<Vec<Vec<S>>>,
    bool,
    Option<Metric<S>>,
    Option<Vec<Vec<S>>>,
);

/// A concrete spinor representation of a Clifford algebra.
pub struct SpinorRep<S: Scalar> {
    idempotent: Multivector<S>,
    basis: Vec<Multivector<S>>,
    gen_matrices: Vec<Vec<Vec<S>>>,
    is_left_regular: bool,
    diagonalized_metric: Option<Metric<S>>,
    orthogonal_basis_in_original: Option<Vec<Vec<S>>>,
}

impl<S: Scalar> SpinorRep<S> {
    /// The idempotent `f` (`f² = f`) generating the represented left ideal.
    pub fn idempotent(&self) -> &Multivector<S> {
        &self.idempotent
    }

    /// A basis of the left ideal `Cl·f`. Direct constructors store a reduced
    /// echelon basis; characteristic-0 general-bilinear reps store the
    /// gauge-transported basis in the same order, which need not remain echelon.
    /// If [`is_left_regular`](Self::is_left_regular) is true, this is the whole
    /// algebra.
    pub fn basis(&self) -> &[Multivector<S>] {
        &self.basis
    }

    /// `gen_matrices()[i]` is the matrix of left multiplication by `eᵢ` on
    /// [`basis`](Self::basis) (indexed `[row][col]`; column `j` is the action
    /// on `basis[j]`).
    pub fn gen_matrices(&self) -> &[Vec<Vec<S>>] {
        &self.gen_matrices
    }

    /// True when the constructor fell back to `f = 1`, i.e. the complete
    /// left-regular representation.
    pub fn is_left_regular(&self) -> bool {
        self.is_left_regular
    }

    /// The diagonal metric used internally when the input metric was
    /// nonorthogonal. For characteristic-0 general-bilinear metrics, this
    /// describes the ordinary `(q,b,a=0)` gauge before the idempotent and basis
    /// were transported back. `None` means the input was already orthogonal.
    pub fn diagonalized_metric(&self) -> Option<&Metric<S>> {
        self.diagonalized_metric.as_ref()
    }

    /// Columns give the orthogonal basis vectors in the original generator basis:
    /// `h_j = Σ_i orthogonal_basis_in_original()[i][j] e_i`. Present exactly when
    /// [`diagonalized_metric`](Self::diagonalized_metric) is present; the
    /// characteristic-0 `a`-gauge transport fixes the generators, so these
    /// coordinates still refer to the original generator basis.
    pub fn orthogonal_basis_in_original(&self) -> Option<&[Vec<S>]> {
        self.orthogonal_basis_in_original.as_deref()
    }

    /// Consumes the representation into its stored components.
    pub fn into_parts(self) -> SpinorRepParts<S> {
        (
            self.idempotent,
            self.basis,
            self.gen_matrices,
            self.is_left_regular,
            self.diagonalized_metric,
            self.orthogonal_basis_in_original,
        )
    }

    /// Attach diagonalization data, keeping the `diagonalized_metric` ⇔
    /// `orthogonal_basis_in_original` pairing enforced by construction: both
    /// fields become `Some` together (the `None`/`None` case is the default
    /// from [`spinor_rep_from_idempotent`]).
    fn with_diagonalization(mut self, metric: Metric<S>, basis: Vec<Vec<S>>) -> Self {
        self.diagonalized_metric = Some(metric);
        self.orthogonal_basis_in_original = Some(basis);
        self
    }
}

/// A sparse/lazy left-regular spinor action. It stores the algebra and computes
/// `e_i · v` on demand, avoiding the `basis_dim²` explicit matrices used by
/// [`SpinorRep`]. This is not a minimal left ideal; it is the complete regular
/// module, but it scales to dimensions where explicit matrices are not sensible.
pub struct LazySpinorRep<S: Scalar> {
    algebra: CliffordAlgebra<S>,
}

impl<S: Scalar> LazySpinorRep<S> {
    /// Read-only access to the algebra this lazy action runs over.
    pub fn algebra(&self) -> &CliffordAlgebra<S> {
        &self.algebra
    }

    /// Apply left multiplication by generator `e_i` to a sparse multivector.
    pub fn apply_generator(&self, i: usize, v: &Multivector<S>) -> Option<Multivector<S>> {
        if i >= self.algebra.dim() {
            return None;
        }
        Some(self.algebra.mul(&self.algebra.e(i), v))
    }

    /// Apply a sparse linear combination `Σ coeffs[i] e_i` by left multiplication.
    pub fn apply_vector(&self, coeffs: &[S], v: &Multivector<S>) -> Option<Multivector<S>> {
        if coeffs.len() != self.algebra.dim() {
            return None;
        }
        let mut out = self.algebra.zero();
        for (i, c) in coeffs.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let term = self.algebra.mul(&self.algebra.e(i), v);
            out = self.algebra.add(&out, &self.algebra.scalar_mul(c, &term));
        }
        Some(out)
    }
}

fn is_idempotent<S: Scalar>(alg: &CliffordAlgebra<S>, f: &Multivector<S>) -> bool {
    &alg.mul(f, f) == f
}

fn commutes<S: Scalar>(alg: &CliffordAlgebra<S>, x: &Multivector<S>, y: &Multivector<S>) -> bool {
    alg.mul(x, y) == alg.mul(y, x)
}

/// Reduced row-echelon basis of the span of `vectors` (each a multivector),
/// keyed by pivot blade-mask, normalized so each pivot coefficient is 1 and is 0
/// in every other basis vector. `None` if a needed pivot is not invertible.
fn rref<S: Scalar>(
    alg: &CliffordAlgebra<S>,
    vectors: &[Multivector<S>],
) -> Option<Vec<(u128, Multivector<S>)>> {
    let mut basis: Vec<(u128, Multivector<S>)> = Vec::new();
    for v in vectors {
        let mut v = v.clone();
        // reduce by existing pivots
        for (p, bvec) in &basis {
            if let Some(c) = v.terms.get(p).cloned() {
                v = alg.add(&v, &alg.scalar_mul(&c.neg(), bvec));
            }
        }
        if v.is_zero() {
            continue;
        }
        let pivot = *v.terms.keys().next().unwrap(); // smallest mask (BTreeMap)
        let lead = v.terms.get(&pivot).cloned().unwrap();
        let linv = lead.inv()?;
        v = alg.scalar_mul(&linv, &v);
        // eliminate this pivot from the existing basis vectors (full reduction)
        for (_, bvec) in &mut basis {
            if let Some(c) = bvec.terms.get(&pivot).cloned() {
                *bvec = alg.add(bvec, &alg.scalar_mul(&c.neg(), &v));
            }
        }
        basis.push((pivot, v));
    }
    basis.sort_by_key(|(p, _)| *p);
    Some(basis)
}

fn blade_count(dim: usize) -> Option<u128> {
    if dim >= MAX_BASIS_DIM || dim > MAX_EXPLICIT_SPINOR_DIM {
        None
    } else {
        Some(1u128 << dim)
    }
}

/// All `blade · f` for blades of the algebra — a spanning set for the left ideal.
fn ideal_spanning_set<S: Scalar>(
    alg: &CliffordAlgebra<S>,
    f: &Multivector<S>,
) -> Option<Vec<Multivector<S>>> {
    let count = blade_count(alg.dim())?;
    Some(
        (0..count)
            .map(|mask| alg.mul(&alg.blade_mask(mask), f))
            .collect(),
    )
}

fn ideal_dim<S: Scalar>(alg: &CliffordAlgebra<S>, f: &Multivector<S>) -> usize {
    let Some(spanning) = ideal_spanning_set(alg, f) else {
        return 0;
    };
    rref(alg, &spanning).map(|b| b.len()).unwrap_or(0)
}

/// Coordinates of `target` in a reduced-echelon `basis` (pivot coefficients).
fn coords<S: Scalar>(
    alg: &CliffordAlgebra<S>,
    basis: &[(u128, Multivector<S>)],
    target: &Multivector<S>,
) -> Option<Vec<S>> {
    let coords: Vec<S> = basis
        .iter()
        .map(|(p, _)| target.terms.get(p).cloned().unwrap_or_else(S::zero))
        .collect();
    let mut recon = alg.zero();
    for (c, (_, b)) in coords.iter().zip(basis.iter()) {
        recon = alg.add(&recon, &alg.scalar_mul(c, b));
    }
    if recon == *target {
        Some(coords)
    } else {
        None
    }
}

fn identity_matrix<S: Scalar>(n: usize) -> Vec<Vec<S>> {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { S::one() } else { S::zero() })
                .collect()
        })
        .collect()
}

fn swap_sym<S: Scalar>(g: &mut [Vec<S>], t: &mut [Vec<S>], k: usize, m: usize) {
    g.swap(k, m);
    for row in g.iter_mut() {
        row.swap(k, m);
    }
    for row in t.iter_mut() {
        row.swap(k, m);
    }
}

fn add_sym<S: Scalar>(g: &mut [Vec<S>], t: &mut [Vec<S>], i: usize, j: usize) {
    let n = g.len();
    for c in 0..n {
        g[i][c] = g[i][c].add(&g[j][c].clone());
    }
    for r in 0..n {
        g[r][i] = g[r][i].add(&g[r][j].clone());
        t[r][i] = t[r][i].add(&t[r][j].clone());
    }
}

fn ensure_pivot<S: Scalar>(g: &mut [Vec<S>], t: &mut [Vec<S>], k: usize) -> bool {
    let n = g.len();
    if !g[k][k].is_zero() {
        return true;
    }
    for m in (k + 1)..n {
        if !g[m][m].is_zero() {
            swap_sym(g, t, k, m);
            return true;
        }
    }
    for i in k..n {
        for j in (i + 1)..n {
            if !g[i][j].is_zero() {
                add_sym(g, t, i, j);
                if i != k {
                    swap_sym(g, t, k, i);
                }
                return true;
            }
        }
    }
    false
}

/// Diagonalize a symmetric metric while tracking the new orthogonal basis in the
/// original basis. `a` is not accepted: this is the ordinary Clifford form, not a
/// general bilinear-gauge representation.
fn diagonalize_with_transform<S: Scalar>(m: &Metric<S>) -> Option<(Metric<S>, Vec<Vec<S>>)> {
    if m.has_upper() {
        return None;
    }
    let two = S::one().add(&S::one());
    let half = two.inv()?;
    let n = m.q.len();
    let mut g = vec![vec![S::zero(); n]; n];
    for (i, qi) in m.q.iter().enumerate() {
        g[i][i] = qi.clone();
    }
    for (&(i, j), bij) in &m.b {
        let off = bij.mul(&half);
        g[i][j] = off.clone();
        g[j][i] = off;
    }
    let mut transform = identity_matrix(n);
    for k in 0..n {
        if !ensure_pivot(&mut g, &mut transform, k) {
            break;
        }
        let pivot_inv = g[k][k].inv()?;
        for r in (k + 1)..n {
            if g[r][k].is_zero() {
                continue;
            }
            let factor = g[r][k].mul(&pivot_inv);
            let row_k = g[k].clone();
            for c in 0..n {
                g[r][c] = g[r][c].sub(&factor.mul(&row_k[c]));
            }
            let col_k: Vec<S> = (0..n).map(|i| g[i][k].clone()).collect();
            for i in 0..n {
                g[i][r] = g[i][r].sub(&factor.mul(&col_k[i]));
                transform[i][r] = transform[i][r].sub(&factor.mul(&transform[i][k].clone()));
            }
        }
    }
    let diag = Metric::diagonal((0..n).map(|i| g[i][i].clone()).collect());
    Some((diag, transform))
}

fn matrix_linear_combination<S: Scalar>(coeffs: &[S], mats: &[Vec<Vec<S>>]) -> Vec<Vec<S>> {
    let k = mats.first().map_or(0, Vec::len);
    let mut out = vec![vec![S::zero(); k]; k];
    for (coeff, mat) in coeffs.iter().zip(mats) {
        if coeff.is_zero() {
            continue;
        }
        for i in 0..k {
            for j in 0..k {
                out[i][j] = out[i][j].add(&coeff.mul(&mat[i][j]));
            }
        }
    }
    out
}

fn spinor_rep_from_idempotent<S: Scalar>(
    alg: &CliffordAlgebra<S>,
    f: Multivector<S>,
    is_left_regular: bool,
) -> Option<SpinorRep<S>> {
    let basis = rref(alg, &ideal_spanning_set(alg, &f)?)?;
    let k = basis.len();

    // gen_matrices[i][row][col]: left multiplication by e_i on the basis.
    let mut gen_matrices = vec![vec![vec![S::zero(); k]; k]; alg.dim()];
    for i in 0..alg.dim() {
        for (col, (_, bvec)) in basis.iter().enumerate() {
            let target = alg.mul(&alg.e(i), bvec);
            let cs = coords(alg, &basis, &target)?;
            for (row, c) in cs.into_iter().enumerate() {
                gen_matrices[i][row][col] = c;
            }
        }
    }

    let basis_vectors = basis.into_iter().map(|(_, v)| v).collect();
    Some(SpinorRep {
        idempotent: f,
        basis: basis_vectors,
        gen_matrices,
        is_left_regular,
        diagonalized_metric: None,
        orthogonal_basis_in_original: None,
    })
}

fn polar_value<S: Scalar>(metric: &Metric<S>, u: &[S], v: &[S]) -> S {
    let mut acc = S::zero();
    for (&(i, j), bij) in &metric.b {
        let cross = u[i].mul(&v[j]).add(&u[j].mul(&v[i]));
        acc = acc.add(&cross.mul(bij));
    }
    acc
}

fn add_scaled_vec<S: Scalar>(out: &mut [S], c: &S, v: &[S]) {
    if c.is_zero() {
        return;
    }
    for (dst, src) in out.iter_mut().zip(v) {
        *dst = dst.add(&c.mul(src));
    }
}

fn scale_vec<S: Scalar>(c: &S, v: &[S]) -> Vec<S> {
    v.iter().map(|x| c.mul(x)).collect()
}

fn char2_polar_rank<S: Scalar>(metric: &Metric<S>) -> Option<usize> {
    if S::characteristic() != 2 || metric.has_upper() {
        return None;
    }
    let n = metric.q.len();
    let mut vectors: Vec<Vec<S>> = (0..n)
        .map(|i| {
            let mut e = vec![S::zero(); n];
            e[i] = S::one();
            e
        })
        .collect();
    let mut pairs = 0usize;

    while let Some(a) = vectors.pop() {
        if let Some(pos) = vectors
            .iter()
            .position(|w| !polar_value(metric, &a, w).is_zero())
        {
            let braw = vectors.swap_remove(pos);
            let c = polar_value(metric, &a, &braw);
            let b = scale_vec(&c.inv()?, &braw);
            for w in vectors.iter_mut() {
                let wb = polar_value(metric, w, &b);
                let wa = polar_value(metric, w, &a);
                let mut nw = w.clone();
                add_scaled_vec(&mut nw, &wb, &a);
                add_scaled_vec(&mut nw, &wa, &b);
                *w = nw;
            }
            pairs += 1;
        }
    }

    Some(2 * pairs)
}

fn char2_metric_is_nonsingular<S: Scalar>(metric: &Metric<S>) -> bool {
    char2_polar_rank(metric) == Some(metric.q.len())
}

fn char2_shrinking_blade_idempotent<S: Scalar>(
    alg: &CliffordAlgebra<S>,
    f: &Multivector<S>,
    current_dim: usize,
) -> Option<(Multivector<S>, usize)> {
    let count = blade_count(alg.dim())?;
    for mask in 1..count {
        let candidate = alg.blade_mask(mask);
        if !is_idempotent(alg, &candidate) {
            continue;
        }
        let f2 = alg.mul(f, &candidate);
        if !is_idempotent(alg, &f2) {
            continue;
        }
        let d2 = ideal_dim(alg, &f2);
        if d2 < current_dim {
            return Some((f2, d2));
        }
    }
    None
}

fn spinor_rep_char2<S: Scalar>(alg: &CliffordAlgebra<S>) -> Option<SpinorRep<S>> {
    if S::characteristic() != 2 || alg.metric.has_upper() {
        return None;
    }
    blade_count(alg.dim())?;
    if !char2_metric_is_nonsingular(&alg.metric) {
        return None;
    }

    let one = alg.scalar(S::one());
    let mut f = one.clone();
    let mut cur = ideal_dim(alg, &f);
    while let Some((next, next_dim)) = char2_shrinking_blade_idempotent(alg, &f, cur) {
        f = next;
        cur = next_dim;
    }
    let is_left_regular = f == one;
    spinor_rep_from_idempotent(alg, f, is_left_regular)
}

fn spinor_rep_orthogonal<S: Scalar>(alg: &CliffordAlgebra<S>) -> Option<SpinorRep<S>> {
    if S::characteristic() != 0 {
        return None;
    }
    blade_count(alg.dim())?;
    if (0..alg.dim()).any(|i| alg.metric.q.get(i).map(|x| x.is_zero()).unwrap_or(true)) {
        return None; // nondegenerate only (no null generators)
    }
    let half = S::one().add(&S::one()).inv()?; // needs ½ (char 0)
    let one = alg.scalar(S::one());

    // Greedily multiply in commuting ½(1+w) factors (w² = +1) while they shrink
    // the represented left ideal. If no cut applies, f=1 gives the full regular
    // representation.
    let mut f = one.clone();
    let mut chosen: Vec<Multivector<S>> = Vec::new();
    let mut cur = ideal_dim(alg, &f);
    loop {
        let mut progressed = false;
        for mask in 1..blade_count(alg.dim())? {
            let w = alg.blade_mask(mask);
            if alg.mul(&w, &w) != one {
                continue; // need w² = +1
            }
            if !chosen.iter().all(|c| commutes(alg, c, &w)) {
                continue;
            }
            let half_factor = alg.scalar_mul(&half, &alg.add(&one, &w));
            let f2 = alg.mul(&f, &half_factor);
            if !is_idempotent(alg, &f2) {
                continue;
            }
            let d2 = ideal_dim(alg, &f2);
            if d2 < cur {
                f = f2;
                chosen.push(w);
                cur = d2;
                progressed = true;
                break;
            }
        }
        if !progressed {
            break;
        }
    }

    let is_left_regular = f == one;
    spinor_rep_from_idempotent(alg, f, is_left_regular)
}

/// Build a concrete spinor representation. For symmetric nonorthogonal metrics,
/// the returned matrices represent the original generators; the idempotent and
/// basis are recorded in the orthogonalized basis named by
/// [`SpinorRep::orthogonal_basis_in_original`]. For characteristic-0
/// general-bilinear metrics, the matrices are built after dropping the
/// antisymmetric `a` gauge and the idempotent/basis are transported back to the
/// original wedge coordinates.
///
/// # Examples
///
/// `Cl(2,0)` over ℚ is a matrix algebra `M₂(ℚ)`; the search finds a
/// two-dimensional left ideal generated by an idempotent `f` (`f² = f`) and one
/// 2×2 matrix per generator. Degenerate metrics are outside this
/// constructor's scope and return `None`; that is a refusal, not a claim that no
/// representation exists.
///
/// ```
/// use ogdoad::clifford::{spinor_rep, CliffordAlgebra, Metric};
/// use ogdoad::scalar::{Rational, Scalar};
///
/// let r = Rational::from_int;
/// let alg = CliffordAlgebra::new(2, Metric::diagonal(vec![r(1), r(1)]));
/// let rep = spinor_rep(&alg).unwrap();
/// let f = rep.idempotent();
/// assert_eq!(&alg.mul(f, f), f);
/// assert_eq!(rep.basis().len(), 2);
/// assert_eq!(rep.gen_matrices().len(), 2);
/// assert!(!rep.is_left_regular());
///
/// let exterior = CliffordAlgebra::new(2, Metric::<Rational>::grassmann(2));
/// assert!(spinor_rep(&exterior).is_none());
/// ```
pub fn spinor_rep<S: Scalar>(alg: &CliffordAlgebra<S>) -> Option<SpinorRep<S>> {
    if alg.metric.has_upper() {
        if S::characteristic() == 2 {
            return None;
        }
        let ordinary = alg.ordinary_gauge_algebra();
        let mut rep = spinor_rep(&ordinary)?;
        rep.idempotent = ordinary.transport_gauge_to(alg, &rep.idempotent)?;
        let mut basis = Vec::with_capacity(rep.basis.len());
        for v in &rep.basis {
            basis.push(ordinary.transport_gauge_to(alg, v)?);
        }
        rep.basis = basis;
        return Some(rep);
    }
    if S::characteristic() == 2 {
        return spinor_rep_char2(alg);
    }
    if alg.metric.b.is_empty() {
        return spinor_rep_orthogonal(alg);
    }
    if S::characteristic() != 0 {
        return None;
    }
    blade_count(alg.dim())?;
    let (diag_metric, transform) = diagonalize_with_transform(&alg.metric)?;
    if diag_metric.q.iter().any(|x| x.is_zero()) {
        return None;
    }
    let diag_alg = CliffordAlgebra::new(alg.dim(), diag_metric.clone());
    let mut rep = spinor_rep_orthogonal(&diag_alg)?;
    let inverse = inverse_matrix(transform.clone())?;
    let mut pulled = Vec::with_capacity(alg.dim());
    for original_i in 0..alg.dim() {
        let coeffs: Vec<S> = (0..alg.dim())
            .map(|orth_k| inverse[orth_k][original_i].clone())
            .collect();
        pulled.push(matrix_linear_combination(&coeffs, &rep.gen_matrices));
    }
    rep.gen_matrices = pulled;
    Some(rep.with_diagonalization(diag_metric, transform))
}

/// Build the sparse/lazy left-regular spinor action. This keeps the same
/// mathematical restrictions as [`spinor_rep`] (nondegenerate characteristic 0
/// or nonsingular characteristic 2, with the characteristic-2 `a` boundary kept)
/// but does not require enumerating all blades or materializing matrices.
pub fn lazy_spinor_rep<S: Scalar>(alg: &CliffordAlgebra<S>) -> Option<LazySpinorRep<S>> {
    match S::characteristic() {
        0 => {
            if alg.dim() >= MAX_BASIS_DIM {
                return None;
            }
            let ordinary = alg.ordinary_gauge_algebra();
            let metric = if ordinary.metric.b.is_empty() {
                ordinary.metric
            } else {
                diagonalize_with_transform(&ordinary.metric)?.0
            };
            if metric.q.iter().any(|x| x.is_zero()) {
                return None;
            }
        }
        2 => {
            if alg.metric.has_upper() {
                return None;
            }
            if !char2_metric_is_nonsingular(&alg.metric) {
                return None;
            }
        }
        _ => return None,
    }
    Some(LazySpinorRep {
        algebra: alg.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clifford::Metric;
    use crate::forms::{classify_rational, BaseField};
    use crate::scalar::{Nimber, Rational};
    use std::collections::BTreeMap;

    fn r(n: i128) -> Rational {
        Rational::from_int(n)
    }

    fn cl(qs: &[i128]) -> CliffordAlgebra<Rational> {
        CliffordAlgebra::new(
            qs.len(),
            Metric::diagonal(qs.iter().map(|&x| r(x)).collect()),
        )
    }

    fn mat_mul(a: &[Vec<Rational>], b: &[Vec<Rational>]) -> Vec<Vec<Rational>> {
        let n = a.len();
        let m = b[0].len();
        let k = b.len();
        let mut out = vec![vec![r(0); m]; n];
        for (i, row) in out.iter_mut().enumerate() {
            for (j, cell) in row.iter_mut().enumerate() {
                let mut acc = r(0);
                for t in 0..k {
                    acc = acc.add(&a[i][t].mul(&b[t][j]));
                }
                *cell = acc;
            }
        }
        out
    }

    fn mat_add(a: &[Vec<Rational>], b: &[Vec<Rational>]) -> Vec<Vec<Rational>> {
        a.iter()
            .zip(b)
            .map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x.add(y)).collect())
            .collect()
    }

    fn scalar_id(s: Rational, n: usize) -> Vec<Vec<Rational>> {
        (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| if i == j { s.clone() } else { r(0) })
                    .collect()
            })
            .collect()
    }

    fn mat_mul_nimber(a: &[Vec<Nimber>], b: &[Vec<Nimber>]) -> Vec<Vec<Nimber>> {
        let n = a.len();
        let m = b[0].len();
        let k = b.len();
        let mut out = vec![vec![Nimber(0); m]; n];
        for (i, row) in out.iter_mut().enumerate() {
            for (j, cell) in row.iter_mut().enumerate() {
                let mut acc = Nimber(0);
                for t in 0..k {
                    acc = acc.add(&a[i][t].mul(&b[t][j]));
                }
                *cell = acc;
            }
        }
        out
    }

    fn mat_add_nimber(a: &[Vec<Nimber>], b: &[Vec<Nimber>]) -> Vec<Vec<Nimber>> {
        a.iter()
            .zip(b)
            .map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x.add(y)).collect())
            .collect()
    }

    fn scalar_id_nimber(s: Nimber, n: usize) -> Vec<Vec<Nimber>> {
        (0..n)
            .map(|i| (0..n).map(|j| if i == j { s } else { Nimber(0) }).collect())
            .collect()
    }

    fn nimber_metric(qs: &[u128], pairs: &[(usize, usize)]) -> Metric<Nimber> {
        let mut b = BTreeMap::new();
        for &(i, j) in pairs {
            b.insert((i, j), Nimber(1));
        }
        Metric::new(qs.iter().map(|&q| Nimber(q)).collect(), b)
    }

    /// Expected minimal-ideal real dimension = matrix_dim · dim_ℝ(base).
    fn expected_ideal_dim(qs: &[i128]) -> usize {
        let t = classify_rational(&cl(qs).metric).unwrap().real_closure;
        let base = match t.base {
            BaseField::R => 1u128,
            BaseField::C => 2u128,
            BaseField::H => 4u128,
        };
        usize::try_from(t.matrix_dim * base).expect("test spinor dimension fits usize")
    }

    fn check_clifford_relations(qs: &[i128]) {
        let alg = cl(qs);
        let rep = spinor_rep(&alg).unwrap();
        let k = rep.basis.len();
        assert!(is_idempotent(&alg, &rep.idempotent), "f² ≠ f");
        assert_eq!(
            k,
            expected_ideal_dim(qs),
            "ideal dim ≠ classifier, q={qs:?}"
        );
        // Mᵢ² = qᵢ·I
        for (i, &qi) in qs.iter().enumerate() {
            let mi = &rep.gen_matrices[i];
            assert_eq!(mat_mul(mi, mi), scalar_id(r(qi), k), "M{i}² ≠ q{i}·I");
        }
        // MᵢMⱼ + MⱼMᵢ = 0 (orthogonal, i≠j)
        for i in 0..qs.len() {
            for j in (i + 1)..qs.len() {
                let mi = &rep.gen_matrices[i];
                let mj = &rep.gen_matrices[j];
                let anti = mat_add(&mat_mul(mi, mj), &mat_mul(mj, mi));
                assert_eq!(anti, scalar_id(r(0), k), "{{M{i},M{j}}} ≠ 0");
            }
        }
    }

    fn check_metric_relations(metric: Metric<Rational>) {
        let alg = CliffordAlgebra::new(metric.q.len(), metric.clone());
        let rep = spinor_rep(&alg).unwrap();
        let k = rep.basis.len();
        for i in 0..alg.dim() {
            let mi = &rep.gen_matrices[i];
            assert_eq!(
                mat_mul(mi, mi),
                scalar_id(metric.q[i].clone(), k),
                "M{i}² does not match q{i}"
            );
        }
        for i in 0..alg.dim() {
            for j in (i + 1)..alg.dim() {
                let mi = &rep.gen_matrices[i];
                let mj = &rep.gen_matrices[j];
                let anti = mat_add(&mat_mul(mi, mj), &mat_mul(mj, mi));
                let bij = metric
                    .b
                    .get(&(i, j))
                    .cloned()
                    .unwrap_or_else(Rational::zero);
                assert_eq!(anti, scalar_id(bij, k), "{{M{i},M{j}}} mismatch");
            }
        }
    }

    fn check_spinor_action_in_basis(metric: Metric<Rational>) -> SpinorRep<Rational> {
        let alg = CliffordAlgebra::new(metric.q.len(), metric);
        let rep = spinor_rep(&alg).unwrap();
        assert!(is_idempotent(&alg, &rep.idempotent), "f² ≠ f");
        for i in 0..alg.dim() {
            for (col, bvec) in rep.basis.iter().enumerate() {
                let target = alg.mul(&alg.e(i), bvec);
                let mut recon = alg.zero();
                for (row, basis_vec) in rep.basis.iter().enumerate() {
                    let coeff = &rep.gen_matrices[i][row][col];
                    recon = alg.add(&recon, &alg.scalar_mul(coeff, basis_vec));
                }
                assert_eq!(
                    recon, target,
                    "M{i} column {col} does not reconstruct e{i}·basis[{col}]"
                );
            }
        }
        rep
    }

    fn check_nimber_metric_relations(metric: Metric<Nimber>) -> SpinorRep<Nimber> {
        let alg = CliffordAlgebra::new(metric.q.len(), metric.clone());
        let rep = spinor_rep(&alg).unwrap();
        let k = rep.basis.len();
        assert!(is_idempotent(&alg, &rep.idempotent), "f² ≠ f");
        for i in 0..alg.dim() {
            let mi = &rep.gen_matrices[i];
            assert_eq!(
                mat_mul_nimber(mi, mi),
                scalar_id_nimber(metric.q[i], k),
                "M{i}² does not match q{i}"
            );
        }
        for i in 0..alg.dim() {
            for j in (i + 1)..alg.dim() {
                let mi = &rep.gen_matrices[i];
                let mj = &rep.gen_matrices[j];
                let anti = mat_add_nimber(&mat_mul_nimber(mi, mj), &mat_mul_nimber(mj, mi));
                let bij = metric.b.get(&(i, j)).copied().unwrap_or(Nimber(0));
                assert_eq!(anti, scalar_id_nimber(bij, k), "{{M{i},M{j}}} mismatch");
            }
        }
        rep
    }

    #[test]
    fn cl20_spinors_are_two_by_two_real() {
        // Cl(2,0) ≅ M₂(ℝ): minimal left ideal is the 2-dim column space.
        check_clifford_relations(&[1, 1]);
    }

    #[test]
    fn cl30_pauli_spinors() {
        // Cl(3,0) ≅ M₂(ℂ): the Pauli representation, real ideal dim 4.
        check_clifford_relations(&[1, 1, 1]);
    }

    #[test]
    fn cl02_quaternion_spinors() {
        // Cl(0,2) ≅ ℍ: no +1-square blade, so f = 1 and the ideal is all of ℍ;
        // M₀² = M₁² = −I and they anticommute (the quaternion relations).
        check_clifford_relations(&[-1, -1]);
        let alg = cl(&[-1, -1]);
        let rep = spinor_rep(&alg).unwrap();
        assert_eq!(rep.basis.len(), 4);
        assert!(rep.is_left_regular);
        // f = 1 (no idempotent factor was found)
        assert_eq!(rep.idempotent, alg.scalar(r(1)));
    }

    #[test]
    fn cl11_split_spinors() {
        // Cl(1,1) ≅ M₂(ℝ): mixed signature, ideal dim 2.
        check_clifford_relations(&[1, -1]);
    }

    #[test]
    fn cl40_spinors() {
        // Cl(4,0) ≅ M₂(ℍ): ideal real dim = 2·4 = 8.
        check_clifford_relations(&[1, 1, 1, 1]);
    }

    #[test]
    fn degenerate_metrics_are_rejected_and_general_bilinear_gauge_is_supported() {
        // null generator
        assert!(spinor_rep(&cl(&[1, 0])).is_none());

        let mut a = std::collections::BTreeMap::new();
        a.insert((0usize, 1usize), r(5));
        let metric = Metric::general(vec![r(1), r(1)], std::collections::BTreeMap::new(), a);
        let alg = CliffordAlgebra::new(2, metric.clone());
        let rep = check_spinor_action_in_basis(metric);
        assert_eq!(rep.basis.len(), 2);
        assert!(lazy_spinor_rep(&alg).is_some());
    }

    #[test]
    fn nonorthogonal_char0_metrics_are_diagonalized_and_pulled_back() {
        // Hyperbolic plane in a null basis: q=[0,0], {e0,e1}=2. The representation
        // is built after diagonalizing to an orthogonal basis, but the returned
        // matrices still satisfy the original generator relations.
        let mut b = std::collections::BTreeMap::new();
        b.insert((0usize, 1usize), r(2));
        let metric = Metric::new(vec![r(0), r(0)], b);
        let alg = CliffordAlgebra::new(2, metric.clone());
        let rep = spinor_rep(&alg).unwrap();
        assert!(rep.diagonalized_metric.is_some());
        assert!(rep.orthogonal_basis_in_original.is_some());
        check_metric_relations(metric);
    }

    #[test]
    fn nonsquare_rational_metrics_get_complete_regular_representation() {
        let alg = cl(&[2]);
        let rep = spinor_rep(&alg).unwrap();
        assert!(rep.is_left_regular);
        assert_eq!(rep.basis.len(), 2);
        let m0 = &rep.gen_matrices[0];
        assert_eq!(mat_mul(m0, m0), scalar_id(r(2), rep.basis.len()));
    }

    #[test]
    fn positive_characteristic_and_non_enumerable_dims_are_rejected() {
        use crate::scalar::Fp;
        let fp_alg = CliffordAlgebra::new(1, Metric::diagonal(vec![Fp::<3>::one()]));
        assert!(spinor_rep(&fp_alg).is_none());

        let large = CliffordAlgebra::new(
            MAX_EXPLICIT_SPINOR_DIM + 1,
            Metric::diagonal(vec![r(1); MAX_EXPLICIT_SPINOR_DIM + 1]),
        );
        assert!(spinor_rep(&large).is_none());
    }

    /// Independent oracle for `char2_polar_rank`: brute-force the radical
    /// dimension by enumerating every `{0,1}`-coefficient vector and counting
    /// which ones pair to zero with every basis generator (checking against
    /// the basis suffices by bilinearity). This is a different algorithm from
    /// the pop-and-pair elimination under test — plain enumeration, not a
    /// symplectic-basis reduction. Valid whenever the metric's `b`-entries are
    /// themselves `{0,1}` (as in the tests below): the radical is then
    /// F_2-rational, and matrix rank does not change under field extension for
    /// a matrix whose entries already live in the base field, so the count
    /// taken over `{0,1}^n` gives the true rank over the ambient scalar field.
    fn brute_force_char2_radical_dim<S: Scalar>(metric: &Metric<S>) -> usize {
        let n = metric.q.len();
        assert!(n <= 20, "brute force is exponential in n");
        let basis: Vec<Vec<S>> = (0..n)
            .map(|i| {
                let mut e = vec![S::zero(); n];
                e[i] = S::one();
                e
            })
            .collect();
        let mut radical_count: u64 = 0;
        'outer: for mask in 0u64..(1u64 << n) {
            let v: Vec<S> = (0..n)
                .map(|i| {
                    if mask & (1 << i) != 0 {
                        S::one()
                    } else {
                        S::zero()
                    }
                })
                .collect();
            for e in &basis {
                if !polar_value(metric, &v, e).is_zero() {
                    continue 'outer;
                }
            }
            radical_count += 1;
        }
        // radical_count is exactly 2^d for the radical's F_2-dimension d.
        radical_count.trailing_zeros() as usize
    }

    #[test]
    fn char2_polar_rank_dim4_nontrivial_pairing_is_full_rank() {
        let metric = nimber_metric(&[1, 1, 1, 1], &[(0, 1), (1, 2), (2, 3), (0, 2)]);
        let rank = char2_polar_rank(&metric).unwrap();
        let expected = metric.q.len() - brute_force_char2_radical_dim(&metric);
        assert_eq!(
            rank, expected,
            "elimination disagrees with brute-force rank"
        );
        assert_eq!(rank, 4, "this coupled pairing pattern is nonsingular");
        assert!(char2_metric_is_nonsingular(&metric));
    }

    #[test]
    fn char2_polar_rank_dim4_singular_pairing_is_rank_deficient() {
        let metric = nimber_metric(&[1, 1, 1, 1], &[(0, 1), (1, 2), (2, 3), (0, 3)]);
        let rank = char2_polar_rank(&metric).unwrap();
        let expected = metric.q.len() - brute_force_char2_radical_dim(&metric);
        assert_eq!(
            rank, expected,
            "elimination disagrees with brute-force rank"
        );
        assert_eq!(rank, 2, "the 4-cycle pairing has a 2-dim radical");
        assert!(rank < metric.q.len());
        assert!(!char2_metric_is_nonsingular(&metric));
    }

    #[test]
    fn char2_hyperbolic_plane_has_blade_idempotent_spinors() {
        let metric = nimber_metric(&[0, 0], &[(0, 1)]);
        let alg = CliffordAlgebra::new(2, metric.clone());
        let rep = check_nimber_metric_relations(metric);
        assert!(!rep.is_left_regular);
        assert_eq!(rep.basis.len(), 2);
        assert_eq!(rep.idempotent, alg.blade(&[0, 1]));
    }

    #[test]
    fn char2_anisotropic_plane_gets_regular_representation() {
        let metric = nimber_metric(&[1, 1], &[(0, 1)]);
        let rep = check_nimber_metric_relations(metric);
        assert!(rep.is_left_regular);
        assert_eq!(rep.basis.len(), 4);
    }

    #[test]
    fn char2_spinors_reject_singular_and_general_bilinear_metrics() {
        let singular = CliffordAlgebra::new(2, Metric::diagonal(vec![Nimber(1), Nimber(1)]));
        assert!(spinor_rep(&singular).is_none());
        assert!(lazy_spinor_rep(&singular).is_none());

        let mut upper = BTreeMap::new();
        upper.insert((0usize, 1usize), Nimber(1));
        let general = CliffordAlgebra::new(
            2,
            Metric::general(vec![Nimber(1), Nimber(1)], BTreeMap::new(), upper),
        );
        assert!(spinor_rep(&general).is_none());
        assert!(lazy_spinor_rep(&general).is_none());
    }

    #[test]
    fn char2_lazy_spinor_action_is_left_regular() {
        let alg = CliffordAlgebra::new(2, nimber_metric(&[0, 0], &[(0, 1)]));
        let lazy = lazy_spinor_rep(&alg).unwrap();
        let one = alg.scalar(Nimber(1));
        let e0 = lazy.apply_generator(0, &one).unwrap();
        assert_eq!(e0, alg.e(0));
        let e0_sq = lazy.apply_generator(0, &e0).unwrap();
        assert_eq!(e0_sq, alg.zero());
        let e1e0 = lazy.apply_generator(1, &alg.e(0)).unwrap();
        let anti = alg.add(&alg.mul(&alg.e(0), &alg.e(1)), &e1e0);
        assert_eq!(anti, one);
    }

    #[test]
    fn lazy_spinor_action_extends_past_explicit_matrix_cap() {
        let large = CliffordAlgebra::new(
            MAX_EXPLICIT_SPINOR_DIM + 1,
            Metric::diagonal(vec![r(1); MAX_EXPLICIT_SPINOR_DIM + 1]),
        );
        assert!(spinor_rep(&large).is_none());
        let lazy = lazy_spinor_rep(&large).unwrap();
        let one = large.scalar(r(1));
        let e0 = lazy.apply_generator(0, &one).unwrap();
        assert_eq!(e0, large.e(0));
        let e0_sq = lazy.apply_generator(0, &e0).unwrap();
        assert_eq!(e0_sq, one);
        assert!(lazy.apply_generator(large.dim(), &one).is_none());
    }

    #[test]
    fn lazy_vector_action_is_linear_and_squares_to_the_metric() {
        let alg = cl(&[1, -1, 2]);
        let lazy = lazy_spinor_rep(&alg).unwrap();
        let one = alg.scalar(r(1));
        let v = [r(3), r(1), r(2)];
        let image = lazy.apply_vector(&v, &one).unwrap();
        let expected = (0..3).fold(alg.zero(), |acc, i| {
            alg.add(
                &acc,
                &alg.scalar_mul(&v[i], &lazy.apply_generator(i, &one).unwrap()),
            )
        });
        assert_eq!(image, expected);
        // q(3, 1, 2) = 9 - 1 + 8
        assert_eq!(lazy.apply_vector(&v, &image).unwrap(), alg.scalar(r(16)));
        assert!(lazy.apply_vector(&v[..2], &one).is_none());
    }
}
