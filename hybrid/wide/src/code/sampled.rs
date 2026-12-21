//! Portable mixed-row evaluation.  Peel two high factors from each row,
//! aggregate the four resulting coefficients, then substitute the last
//! two challenges just once for the whole row.
use super::{Code, E, F, P};

#[derive(Clone, Copy)]
struct Term {
    low: E,
    coeff: [F; 4],
}

// Each product is < 2^62. With at most 2^16 taps even an unreduced
// quadratic dot product weighted by NR is below 2^82. The high part
// above bit 62 has < 20 bits. Fold it before the final word reduction.
#[inline(always)]
fn reduce(x: u128) -> u32 {
    const R: u64 = (1u64 << 62) % P as u64;
    (((x as u64 & ((1u64 << 62) - 1)) + (x >> 62) as u64 * R) % P as u64) as u32
}

#[inline(always)]
fn accum(z: &mut [u128; 2], y: F, a: F) {
    let x = y.0 as u64;
    let y = y.1 as u64;
    let b = a.1 as u64;
    let a = a.0 as u64;
    z[0] += (x * a) as u128 + (y * b) as u128 * F::NR as u128;
    z[1] += (y * a + x * b) as u128;
}

#[inline]
fn dot<const I: usize>(v: &[Term]) -> E {
    // One pass per coefficient keeps the live accumulator count small.
    let mut s = [[0u128; 2]; 3];
    for term in v {
        let E(x, y, z) = term.low;
        let a = term.coeff[I];
        accum(&mut s[0], x, a);
        accum(&mut s[1], y, a);
        accum(&mut s[2], z, a);
    }
    let [a, b, c] = s.map(|[x, y]| F(reduce(x), reduce(y)));
    E(a, b, c)
}

impl Code {
    /// For each tap with scalar c and high factors 1+aX and 1+bY,
    /// update the four moments of the low MLE with c, ca, cb and cab.
    /// Multiplicity is retained in both sets of sums.
    pub(crate) fn sampled(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(ids.len(), eta.len());
        assert_eq!(point.len(), self.k.ilog2() as usize);
        assert_eq!(self.b, 4);
        assert!(self.d > 0 && self.d <= 65536 && self.slopes.len() >= 3);
        if ids.len() <= 1 {
            return ids
                .iter()
                .zip(eta)
                .fold(E::ZERO, |s, (&j, &w)| s + w * self.eval(j, point));
        }
        let m = self.roots.len();
        let n = self.n / 8;
        let mut low = vec![E::ZERO; n];
        let l = self.slopes.len();
        let u = point[l + 1];
        let v = point[l];
        // Seed polynomial evaluated at a root in F_p.  Opposite roots
        // have identical even terms and opposite odd terms.
        let uv = u * v;
        let (x0, x1, x2, x3) = (E::ONE - u - v + uv, u - uv, v - uv, uv);
        for j in 0..m / 2 {
            let even = x0 + x2 * self.roots[2 * j];
            let odd = x1 * self.roots[j] + x3 * self.roots[(3 * j) & (m - 1)];
            low[j] = even + odd;
            low[m / 2 + j] = even - odd;
        }
        for (layer, &t) in self.slopes[..l - 3].iter().zip(point[3..l].iter().rev()) {
            let (left, right) = low.split_at_mut(layer.len());
            for ((a, b), &s) in left.iter_mut().zip(right).zip(layer) {
                let z = *a * t;
                *a += z * (s.get() - F::ONE);
                *b = *a + z;
            }
        }
        let x = point[0];
        let y = point[1];
        let xy = x * y;
        let mut tmp = Vec::with_capacity(self.d);
        let mut result = E::ZERO;
        for (&j, &weight) in ids.iter().zip(eta) {
            tmp.clear();
            self.terms(j, |i, c| {
                let a = Self::factor(&self.slopes[l - 1], i) - F::ONE;
                let b = Self::factor(&self.slopes[l - 2], i) - F::ONE;
                let h = Self::factor(&self.slopes[l - 3], i) - F::ONE;
                let z = low[i & (n - 1)];
                let ca = c * a;
                tmp.push(Term {
                    low: z * (E::ONE + point[2] * h),
                    coeff: [c, ca, c * b, ca * b],
                });
            });
            let row =
                dot::<0>(&tmp) + x * dot::<1>(&tmp) + y * dot::<2>(&tmp) + xy * dot::<3>(&tmp);
            result += weight * row;
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Tape;

    #[test]
    fn mixed_moments_match_reference() {
        for stage in 1..=3 {
            let mut t = Tape::new(b"sampled-moments");
            let mut s = t.clone();
            let c = Code::build(stage, &mut t, false);
            let lean = Code::build(stage, &mut s, true);
            let mut ids = vec![0, c.n - 1, 0, c.n / 2, c.n / 3, c.n - 1];
            ids.extend((0..54).map(|_| t.index(c.n)));
            let eta = t.vector(ids.len());
            let vars = c.k.ilog2() as usize;
            let p = t.vector(vars);
            for n in [0, 1, 2, ids.len()] {
                let expected = c.eval_batch(&ids[..n], &eta[..n], &p);
                assert_eq!(c.sampled(&ids[..n], &eta[..n], &p), expected);
                assert_eq!(lean.sampled(&ids[..n], &eta[..n], &p), expected);
            }
            for v in [E::ZERO, E::ONE, -E::ONE] {
                let p = vec![v; vars];
                let expected = ids
                    .iter()
                    .zip(&eta)
                    .fold(E::ZERO, |s, (&i, &w)| s + w * c.eval(i, &p));
                assert_eq!(c.sampled(&ids, &eta, &p), expected);
            }
        }
    }

    #[test]
    fn long_maximal_residue_dot() {
        let top = F(P - 1, P - 1);
        let e = E(top, top, top);
        let v = vec![
            Term {
                low: e,
                coeff: [top; 4]
            };
            65536
        ];
        assert_eq!(dot::<3>(&v), e * top * F(65536, 0));
    }
}
