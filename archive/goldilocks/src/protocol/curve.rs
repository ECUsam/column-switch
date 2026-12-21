//! Endpoint-preserving sumcheck. No point values in this wire format.
//! All public directions are sampled after the current root is fixed.
use super::*;
const B: usize = 29;
// Independent materialization including the all-ones prefix on every suffix.
#[cfg(test)]
pub(super) fn explicit(terms: &[Term<'_>], alphas: &[E]) -> E {
    let mut total = vec![E::ZERO; 1 << alphas.len()];
    for term in terms {
        let local = match term {
            Term::Eq(g, start, z) => {
                assert_eq!(start + z.len(), alphas.len());
                eqrow(*g, z)
            }
            Term::Block(start, data) => {
                let mut sum = vec![E::ZERO; 1 << (alphas.len() - start)];
                let mut tmp = Vec::new();
                for f in data {
                    f.expand(f.c, &mut tmp);
                    for (a, b) in sum.iter_mut().zip(&tmp) {
                        *a += *b
                    }
                }
                sum
            }
            Term::Column(g, start, st, j) => {
                let mut sum = vec![E::ZERO; 1 << (alphas.len() - start)];
                st.terms(*j, |idx, c| {
                    let mut val = vec![*g * c];
                    st.visit(idx, |u| {
                        let mut r = Vec::with_capacity(val.len() * 2);
                        for &x in &val {
                            r.extend([x, x * u]);
                        }
                        val = r;
                    });
                    add_vec(&mut sum, val);
                });
                sum
            }
            Term::Wide(_, _) => unreachable!(),
        };
        for (i, x) in total.iter_mut().enumerate() {
            *x += local[i & (local.len() - 1)];
        }
    }
    dot(&total, &eqrow(E::ONE, alphas))
}
pub(super) struct Probe {
    // One [1,a,b,c] per adjacent pair of bits, high to low, then [1,a] if odd.
    factors: Vec<E>,
    len: usize,
    c: E,
    d: E,
}
pub(super) type Frame = Vec<Probe>;
// The product of selected tensor entries has a distinct leading monomial
// in two indeterminates. Each 2-by-2 factor has determinant one.
fn factors(fs: &mut Tape, bits: usize) -> Vec<E> {
    let n = 3 * (bits / 2) + bits % 2;
    if crate::engine::full_probe() {
        return fs.vector(n);
    }
    let (mut u, mut v) = (fs.ext(), fs.ext());
    let mut f = Vec::with_capacity(n);
    for _ in 0..bits / 2 {
        f.extend([u, v, E::ONE + u * v]);
        u = u * u;
        v = v * v;
    }
    if bits % 2 == 1 {
        f.push(u);
    }
    f
}
pub(super) fn draw(fs: &mut Tape, bits: usize) -> Frame {
    (0..B)
        .map(|_| Probe {
            factors: factors(fs, bits),
            len: bits,
            c: fs.ext(),
            d: fs.ext(),
        })
        .collect()
}
// Both indices start at zero: H[l] = sum_i z[i]^(l+i+2).
// Store a geometric progression as radix-four factors so that both halves
// share their tensor and differ only by the multiplier z[i]^(2^bits).
pub(super) fn recycled(z: &[E], bits: usize) -> Frame {
    assert_eq!(z.len(), 27);
    z.iter()
        .enumerate()
        .map(|(i, &a)| {
            let mut c = a * a;
            let mut power = a;
            let mut exponent = i;
            while exponent != 0 {
                if exponent & 1 == 1 {
                    c = c * power;
                }
                exponent >>= 1;
                if exponent != 0 {
                    power = power * power;
                }
            }
            let mut factors = vec![E::ZERO; 3 * (bits / 2) + bits % 2];
            let mut p = a;
            if bits % 2 == 1 {
                *factors.last_mut().unwrap() = p;
                p = p * p;
            }
            for block in factors.chunks_exact_mut(3).rev() {
                let p2 = p * p;
                block.copy_from_slice(&[p, p2, p2 * p]);
                p = p2 * p2;
            }
            Probe {
                factors,
                len: bits,
                c,
                d: c * p,
            }
        })
        .collect()
}
impl Probe {
    // Evaluate the same linear functional on the two halves in one pass.
    fn pair(&self, x: &[E], tmp: &mut Vec<E>) -> (E, E) {
        tmp.clear();
        let mut end = self.factors.len();
        if self.len % 2 == 1 {
            end -= 1;
            let f = self.factors[end];
            tmp.extend(x.chunks_exact(2).map(|b| b[0] + f * b[1]));
        } else {
            tmp.extend_from_slice(x);
        }
        while end != 0 {
            end -= 3;
            let f = &self.factors[end..];
            let n = tmp.len() / 4;
            for i in 0..n {
                let p = 4 * i;
                tmp[i] = tmp[p] + f[0] * tmp[p + 1] + f[1] * tmp[p + 2] + f[2] * tmp[p + 3];
            }
            tmp.truncate(n);
        }
        debug_assert_eq!(tmp.len(), 2);
        (tmp[0], tmp[1])
    }
    fn expand(&self, scale: E, buf: &mut Vec<E>) {
        buf.clear();
        buf.push(scale);
        let mut end = self.factors.len();
        if self.len % 2 == 1 {
            end -= 1;
            buf.push(scale * self.factors[end]);
        }
        while end != 0 {
            end -= 3;
            let n = buf.len();
            for k in 0..3 {
                let c = self.factors[end + k];
                for j in 0..n {
                    buf.push(buf[j] * c);
                }
            }
        }
    }
    pub(super) fn at(&self, z: &[E], slow: bool) -> E {
        assert_eq!(z.len(), self.len);
        let mut val = self.c;
        for (v, f) in z.chunks_exact(2).zip(self.factors.chunks_exact(3)) {
            let (a, b) = (v[0], v[1]);
            let factor = if slow {
                (E::ONE - a) * (E::ONE - b)
                    + (E::ONE - a) * b * f[0]
                    + a * (E::ONE - b) * f[1]
                    + a * b * f[2]
            } else {
                interp(interp(E::ONE, f[0], b), interp(f[1], f[2], b), a)
            };
            val = val * factor;
        }
        if z.len() % 2 != 0 {
            val = val * interp(E::ONE, *self.factors.last().unwrap(), *z.last().unwrap());
        }
        val
    }
}
// R(t) = <h0+t*h1, (1-t)x0+t x1>. Return its three coefficients.
pub(super) fn measure(data: &Frame, x: &[E], tmp: &mut Vec<E>) -> [E; 3] {
    if x.len() >= 4096 && crate::engine::workers::count() > 1 {
        let mut storage = [[E::ZERO; 3]; B];
        let values = &mut storage[..data.len()];
        crate::engine::workers::divide(values, 1, 3, |off, dst| {
            let mut scratch = Vec::with_capacity(x.len());
            for (i, v) in dst.iter_mut().enumerate() {
                let f = &data[off + i];
                let (u, b) = f.pair(x, &mut scratch);
                let d = b - u;
                *v = [f.c * u, f.c * d + f.d * u, f.d * d];
            }
        });
        return std::array::from_fn(|j| values.iter().fold(E::ZERO, |a, v| a + v[j]));
    }
    let mut r = [E::ZERO; 3];
    for f in data {
        let (v, b) = f.pair(x, tmp);
        let d = b - v;
        r[0] += f.c * v;
        r[1] += f.c * d + f.d * v;
        r[2] += f.d * d;
    }
    r
}
pub(super) fn combine(p: [E; 3], r: [E; 3]) -> [E; 5] {
    [
        p[0],
        p[1] + r[0],
        p[2] + r[1] - r[0],
        r[2] - r[1],
        E::ZERO - r[2],
    ]
}
pub(super) fn start(
    fs: &mut Tape,
    proof: &mut Vec<u8>,
    x: &[E],
    tmp: &mut Vec<E>,
) -> (Frame, [E; 3]) {
    let data = draw(fs, x.len().ilog2() as usize - 1);
    start_frame(fs, proof, x, tmp, data)
}
pub(super) fn start_recycled(
    fs: &mut Tape,
    proof: &mut Vec<u8>,
    x: &[E],
    tmp: &mut Vec<E>,
    z: &[E],
) -> (Frame, [E; 3]) {
    let data = recycled(z, x.len().ilog2() as usize - 1);
    start_frame(fs, proof, x, tmp, data)
}
fn start_frame(
    fs: &mut Tape,
    proof: &mut Vec<u8>,
    x: &[E],
    tmp: &mut Vec<E>,
    data: Frame,
) -> (Frame, [E; 3]) {
    let r = measure(&data, x, tmp);
    let off = proof.len();
    (r[2] - r[1]).put(proof);
    fs.absorb(24, &proof[off..]);
    (data, r)
}
pub(super) fn prove_round(
    fs: &mut Tape,
    proof: &mut Vec<u8>,
    x: &mut Vec<E>,
    w: &mut Vec<E>,
    first: Option<(Frame, [E; 3])>,
    tmp: &mut Vec<E>,
) {
    let skip = first.is_some();
    let (data, r) = first.unwrap_or_else(|| {
        let data = draw(fs, x.len().ilog2() as usize - 1);
        let r = measure(&data, x, tmp);
        (data, r)
    });
    let p = combine(quad(x, w), r);
    let start = proof.len();
    p[0].put(proof);
    p[2].put(proof);
    if !skip {
        p[3].put(proof);
    }
    p[4].put(proof);
    fs.absorb(25, &proof[start..]);
    let t = fs.ext();
    fold(x, t);
    fold(w, t);
    let u = t * (E::ONE - t);
    if w.len() >= 2048 && crate::engine::workers::count() > 1 {
        let jobs = crate::engine::workers::count().min(8);
        let mut partial = vec![vec![E::ZERO; w.len()]; jobs];
        crate::engine::workers::divide(&mut partial, 1, 1, |start, out| {
            let mut scratch = Vec::with_capacity(x.len());
            for (k, v) in out.iter_mut().enumerate() {
                for f in data.iter().skip(start + k).step_by(jobs) {
                    f.expand(u * (f.c + t * f.d), &mut scratch);
                    for (a, b) in v.iter_mut().zip(&scratch) {
                        *a += *b;
                    }
                }
            }
        });
        for v in &partial {
            for (a, b) in w.iter_mut().zip(v) {
                *a += *b;
            }
        }
        return;
    }
    for f in data {
        f.expand(u * (f.c + t * f.d), tmp);
        for (a, &b) in w.iter_mut().zip(tmp.iter()) {
            *a += b;
        }
    }
}
pub(super) fn read_start(fs: &mut Tape, proof: &mut &[u8], bits: usize) -> Option<(Frame, E)> {
    let data = draw(fs, bits);
    let h = read_es(proof, 1, fs, 24)?[0];
    Some((data, h))
}
pub(super) fn verify_round(
    fs: &mut Tape,
    proof: &mut &[u8],
    bits: usize,
    target: &mut E,
    first: Option<(Frame, E)>,
) -> Option<(E, Frame)> {
    let (mut data, c) = match first {
        Some((d, k)) => (d, Some(k)),
        None => (draw(fs, bits), None),
    };
    let p = read_es(proof, if c.is_some() { 3 } else { 4 }, fs, 25)?;
    let (g0, g2, g3, g4) = (p[0], p[1], c.unwrap_or(p[2]), *p.last()?);
    let g1 = *target - g0 - g0 - g2 - g3 - g4;
    let t = fs.ext();
    *target = g0 + t * (g1 + t * (g2 + t * (g3 + t * g4)));
    let u = t * (E::ONE - t);
    for v in &mut data {
        v.c = u * (v.c + t * v.d);
    }
    Some((t, data))
}
#[test]
fn recycled_powers_and_transcript() {
    let mut rng = Tape::new(b"recycled powers");
    let mut z = rng.vector(27);
    z[0] = E::ZERO;
    z[1] = E::ONE;
    for bits in [0, 1, 2, 3, 6, 8, 11, 14] {
        let n = 1usize << bits;
        let x = rng.vector(2 * n);
        let mut direct = vec![E::ZERO; 2 * n];
        for (i, &a) in z.iter().enumerate() {
            let mut power = E::ONE;
            for _ in 0..i + 2 {
                power = power * a;
            }
            for y in &mut direct {
                *y += power;
                power = power * a;
            }
        }
        let (h0, h1) = direct.split_at(n);
        let (x0, x1) = x.split_at(n);
        let mut tmp = Vec::new();
        let mut fs = Tape::new(b"recycled header");
        let mut reference = Tape::new(b"recycled header");
        let mut proof = vec![0xab];
        let (frame, r) = start_recycled(&mut fs, &mut proof, &x, &mut tmp, &z);
        assert_eq!(frame.len(), z.len());
        let a = dot(h0, x0);
        let b = dot(h0, x1);
        let c = dot(h1, x0);
        let d = dot(h1, x1);
        assert_eq!(r, [a, b - a + c, d - c]);
        let mut expected = vec![0xab];
        (a - b + d - c - c).put(&mut expected);
        assert_eq!(proof, expected);
        reference.absorb(24, &expected[1..]);
        assert_eq!(fs.ext(), reference.ext());

        let point = rng.vector(bits);
        let weights = eqrow(E::ONE, &point);
        let mut full = vec![E::ZERO; 2 * n];
        let mut value = E::ZERO;
        for f in &frame {
            value += f.at(&point, false);
            assert_eq!(f.at(&point, false), f.at(&point, true));
            for (row, scale) in full.chunks_exact_mut(n).zip([f.c, f.d]) {
                f.expand(scale, &mut tmp);
                for (dest, &src) in row.iter_mut().zip(&tmp) {
                    *dest += src;
                }
            }
        }
        assert_eq!(full, direct);
        assert_eq!(value, dot(&weights, h0));
        let w = rng.vector(2 * n);
        let p = combine(quad(&x, &w), r);
        let t = rng.ext();
        let mut wt = w;
        let mut xt = x;
        fold(&mut xt, t);
        fold(&mut wt, t);
        for i in 0..n {
            wt[i] += t * (E::ONE - t) * (h0[i] + t * h1[i]);
        }
        assert_eq!(
            p.iter().rev().fold(E::ZERO, |v, &c| c + t * v),
            dot(&xt, &wt)
        );
    }
}
#[test]
fn endpoint_and_dual() {
    let mut fs = Tape::new(b"curve algebra");
    for lg in [1, 2, 3, 4, 5, 7, 10, 14] {
        let n = 1 << lg;
        let x = fs.vector(2 * n);
        let w = fs.vector(2 * n);
        let probe = draw(&mut fs, lg);
        let mut tmp = vec![];
        let r = measure(&probe, &x, &mut tmp);
        let p = combine(quad(&x, &w), r);
        assert_eq!(p[0] + p.iter().fold(E::ZERO, |a, &b| a + b), dot(&x, &w));
        for t in [E::ZERO, E::ONE, fs.ext()] {
            let mut xt = x.clone();
            let mut wt = w.clone();
            fold(&mut xt, t);
            fold(&mut wt, t);
            let z = fs.vector(lg);
            for f in &probe {
                f.expand(f.c, &mut tmp);
                assert_eq!(tmp.len(), n);
                assert_eq!(dot(&eqrow(E::ONE, &z), &tmp), f.at(&z, false));
                assert_eq!(f.at(&z, false), f.at(&z, true));
                f.expand(t * (E::ONE - t) * (f.c + t * f.d), &mut tmp);
                for (a, &b) in wt.iter_mut().zip(&tmp) {
                    *a += b;
                }
            }
            assert_eq!(
                p.iter().rev().fold(E::ZERO, |a, &b| b + a * t),
                dot(&xt, &wt)
            );
        }
    }
}
