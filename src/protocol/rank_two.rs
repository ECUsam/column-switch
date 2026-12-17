//! Experimental first stage. The same tail code and its original OOD mechanism follow.
//! alpha and gamma are the coefficients of the two post-split weight vectors.
//! For dependent directions still keep two pivots. Always send both inner products.
use super::*;
pub(super) fn powers(z: E, n: usize) -> Vec<E> {
    let mut v = Vec::with_capacity(n);
    let mut a = E::ONE;
    for _ in 0..n {
        v.push(a);
        a = a * z;
    }
    v
}
pub(super) fn factors(mut z: E, lg: usize) -> Vec<[E; 2]> {
    let mut r = Vec::new();
    for _ in 0..lg {
        r.push([E::ONE, z]);
        z = z * z;
    }
    r.reverse();
    r
}
pub(super) fn ip(v: &[E], x: &[F]) -> E {
    assert_eq!(v.len(), x.len());
    assert_eq!(x.len() % 32, 0);
    v.chunks_exact(32)
        .zip(x.chunks_exact(32))
        .fold(E::ZERO, |a, (b, c)| a + E::dot(b, c))
}
pub(super) fn tag(x: &[F], k: usize, z: E) -> (E, Vec<E>) {
    let f = powers(z, k);
    let right = x.chunks_exact(k).map(|v| ip(&f, v)).collect::<Vec<_>>();
    let g = powers(f[k - 1] * z, right.len());
    let h = right.iter().zip(g).fold(E::ZERO, |s, (&v, a)| s + v * a);
    (h, right)
}
struct Split {
    p: [usize; 2],
    rest: Vec<usize>,
    alpha: Vec<E>,
    gamma: Vec<E>,
    lg: usize,
}
impl Split {
    fn new(c: usize, point: &[E], z: E, eta: E) -> Self {
        let lg = point.len() - c;
        let mut hop = z;
        for _ in 0..lg {
            hop = hop * hop
        }
        let alpha = eqrow(E::ONE, &point[..c]);
        let gamma = powers(hop, 1 << c)
            .into_iter()
            .map(|v| eta * v)
            .collect::<Vec<_>>();
        let i = alpha.iter().position(|v| *v != E::ZERO).unwrap();
        let j = (0..alpha.len())
            .find(|&j| alpha[i] * gamma[j] != alpha[j] * gamma[i])
            .unwrap_or(if i == 0 { 1 } else { 0 });
        Self {
            p: [i, j],
            rest: (0..alpha.len()).filter(|&k| k != i && k != j).collect(),
            alpha,
            gamma,
            lg,
        }
    }
    fn projectors(&self, fs: &mut Tape) -> [Vec<E>; 2] {
        std::array::from_fn(|a| {
            let mut u = vec![E::ZERO; self.alpha.len()];
            u[self.p[a]] = E::ONE;
            for &j in &self.rest {
                u[j] = fs.ext();
            }
            u
        })
    }
    fn coefficients(&self, f: &[E]) -> [E; 2] {
        [f[self.p[0]], f[self.p[1]]]
    }
}
pub(super) fn prove(
    st: &Code,
    state: &State,
    point: &[E],
    fs: &mut Tape,
    proof: &mut Vec<u8>,
) -> (Vec<E>, Vec<E>) {
    let k = st.d;
    let z = state.anchor[0][0];
    let b = Split::new(st.c, point, z, fs.ext());
    let f = eqrow(E::ONE, &point[st.c..]);
    let g = powers(z, k);
    let row = |i: usize| &state.base[i * k..(i + 1) * k];
    let start = proof.len();
    for &i in &b.rest {
        ip(&f, row(i)).put(proof);
        state.cached[i].put(proof);
    }
    fs.absorb(20, &proof[start..]);
    let u = b.projectors(fs);
    let mut y = Vec::with_capacity(2 * k);
    let mut weights = Vec::with_capacity(2 * k);
    for a in 0..2 {
        let p = b.p[a];
        y.extend(row(p).iter().copied().map(E::from));
        let dst = &mut y[a * k..];
        for &i in &b.rest {
            let c = u[a][i];
            for (o, &x) in dst.iter_mut().zip(row(i)) {
                *o += c * x;
            }
        }
        weights.extend(
            f.iter()
                .zip(&g)
                .map(|(&v, &h)| v * b.alpha[p] + h * b.gamma[p]),
        );
    }
    (y, weights)
}
pub(super) fn prepare(
    st: &Code,
    pt: &[E],
    z: E,
    tag: E,
    fs: &mut Tape,
    proof: &mut &[u8],
    target: &mut E,
    terms: &mut Vec<Term>,
) -> Option<[Vec<E>; 2]> {
    let eta = fs.ext();
    *target += eta * tag;
    let b = Split::new(st.c, pt, z, eta);
    let h = read_es(proof, 2 * b.rest.len(), fs, 20)?;
    let u = b.projectors(fs);
    for (&i, hh) in b.rest.iter().zip(h.chunks_exact(2)) {
        let delta = |f: &[E]| f[b.p[0]] * u[0][i] + f[b.p[1]] * u[1][i] - f[i];
        *target += delta(&b.alpha) * hh[0] + delta(&b.gamma) * hh[1];
    }
    terms.push(Term::Wide(
        b.coefficients(&b.alpha),
        pt[st.c..].iter().map(|&a| [E::ONE - a, a]).collect(),
    ));
    terms.push(Term::Wide(b.coefficients(&b.gamma), factors(z, b.lg)));
    Some(u)
}
pub(super) fn add_row(st: &Code, j: usize, w: &mut [E], fs: &mut Tape) {
    let k = st.d;
    let row = product(F::ONE, &st.factors(j));
    for chunk in w.chunks_exact_mut(k) {
        let a = fs.ext();
        for (r, &x) in chunk.iter_mut().zip(&row) {
            *r += a * x;
        }
    }
}
pub(super) fn sample(
    st: &Code,
    j: usize,
    mut data: &[u8],
    u: &[Vec<E>; 2],
    fs: &mut Tape,
    target: &mut E,
    terms: &mut Vec<Term>,
) -> Option<()> {
    let mut a = [F(0); 32];
    for x in &mut a[..st.rows()] {
        *x = F::take(&mut data)?;
    }
    if !data.is_empty() {
        return None;
    }
    let b = [fs.ext(), fs.ext()];
    for i in 0..2 {
        *target += b[i] * E::dot(&u[i], &a[..st.rows()]);
    }
    terms.push(Term::Wide(
        b,
        st.factors(j)
            .iter()
            .map(|p| [E::from(p[0]), E::from(p[1])])
            .collect(),
    ));
    Some(())
}
