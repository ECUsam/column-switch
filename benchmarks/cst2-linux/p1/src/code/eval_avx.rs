//! Four independent rows per register. Every lane holds one canonical
//! prime-field residue in its lower 32 bits. Only constants use Montgomery.
use super::{Code, Tap, Weight, E, F, P};
use std::arch::x86_64::*;

type V = __m256i;
type Four = [V; 6];
type Matrix = [[u32; 6]; 6];
const _: () = assert!(size_of::<E>() == 24 && size_of::<F>() == 8 && P < (1 << 31));
const _: () = assert!(if cfg!(feature = "baby") {
    E::C.0 == 2 && E::C.1 == 0
} else {
    E::C.0 == 1 && E::C.1 == 1
});
/// 2^32 mod p: the Montgomery factor of the canonical-multiplier kernels.
const R: u32 = ((1u64 << 32) % P as u64) as u32;

/// Write multiplication by a fixed t in basis 1,z,u,zu,u²,zu².
/// Each 2x2 block is multiplication by an element of F.
fn matrix(E(a, b, c): E) -> Matrix {
    let ca = c * E::C;
    let ba = b * E::C;
    let mut m = [[0; 6]; 6];
    for (j, row) in [[a, ca, ba], [b, a, ca], [c, b, a]].into_iter().enumerate() {
        for (k, f) in row.into_iter().enumerate() {
            let w = Weight::new(f);
            m[2 * j][2 * k] = w.a;
            m[2 * j][2 * k + 1] = w.nb;
            m[2 * j + 1][2 * k] = w.b;
            m[2 * j + 1][2 * k + 1] = w.a;
        }
    }
    m
}

#[inline(always)]
unsafe fn splat(x: u32) -> V {
    _mm256_set1_epi32(x as i32)
}

#[inline(always)]
unsafe fn add(x: V, y: V) -> V {
    let sum = _mm256_add_epi32(x, y);
    _mm256_min_epu32(sum, _mm256_sub_epi32(sum, splat(P)))
}

#[inline(always)]
unsafe fn sub(x: V, y: V) -> V {
    let d = _mm256_sub_epi32(x, y);
    _mm256_min_epu32(d, _mm256_add_epi32(d, splat(P)))
}

// R=2^32. Subtract pR exactly when a lane is >=pR. The low bits
// are unchanged and unsigned min on the two high words tests for borrow.
#[inline(always)]
unsafe fn trim(x: V) -> V {
    _mm256_min_epu32(x, _mm256_sub_epi64(x, _mm256_set1_epi64x((P as i64) << 32)))
}

#[inline(always)]
unsafe fn reduce(x: V) -> V {
    // x < pR. For both primes 2-p is p^-1 modulo R, so the quotient
    // (x - (x/p mod R)*p)/R is integral and in (-p,p).
    let q = _mm256_mul_epu32(x, splat(2u32.wrapping_sub(P)));
    let v = _mm256_srli_epi64::<32>(_mm256_sub_epi64(x, _mm256_mul_epu32(q, splat(P))));
    _mm256_min_epu32(v, _mm256_add_epi32(v, splat(P)))
}

#[inline(always)]
unsafe fn pair(a: V, b: V, c: V, d: V) -> V {
    _mm256_add_epi64(_mm256_mul_epu32(a, b), _mm256_mul_epu32(c, d))
}

#[inline(always)]
unsafe fn times(x: Four, m: &Matrix) -> Four {
    let mut out = [_mm256_setzero_si256(); 6];
    for (dst, a) in out.iter_mut().zip(m) {
        // Each pair is <2p²<pR. Thus each add before trim is <2pR<2^64.
        let v0 = pair(x[0], splat(a[0]), x[1], splat(a[1]));
        let v1 = pair(x[2], splat(a[2]), x[3], splat(a[3]));
        let v2 = pair(x[4], splat(a[4]), x[5], splat(a[5]));
        let acc = trim(_mm256_add_epi64(v0, v1));
        *dst = reduce(trim(_mm256_add_epi64(acc, v2)));
    }
    out
}

#[inline(always)]
unsafe fn packed(v: [u32; 4]) -> V {
    _mm256_cvtepu32_epi64(_mm_setr_epi32(
        v[0] as i32,
        v[1] as i32,
        v[2] as i32,
        v[3] as i32,
    ))
}

/// Lane-wise products with four Montgomery-form quadratic multipliers.
#[inline(always)]
unsafe fn scale_words(x: Four, a: V, b: V, nb: V) -> Four {
    let mut out = [_mm256_setzero_si256(); 6];
    for j in [0, 2, 4] {
        out[j] = reduce(pair(x[j], a, x[j + 1], nb));
        out[j + 1] = reduce(pair(x[j + 1], a, x[j], b));
    }
    out
}

#[inline(always)]
unsafe fn scale(x: Four, w: [Weight; 4]) -> Four {
    scale_words(
        x,
        packed(w.map(|t| t.a)),
        packed(w.map(|t| t.b)),
        packed(w.map(|t| t.nb)),
    )
}

/// NR times canonical residues held in the low halves (Shoup).
#[inline(always)]
unsafe fn times_nr(v: V) -> V {
    const S: u32 = (((F::NR as u64) << 32) / P as u64) as u32;
    let q = _mm256_srli_epi64::<32>(_mm256_mul_epu32(v, splat(S)));
    let z = _mm256_sub_epi32(
        _mm256_mullo_epi32(v, splat(F::NR)),
        _mm256_mullo_epi32(q, splat(P)),
    );
    _mm256_min_epu32(z, _mm256_sub_epi32(z, splat(P)))
}

/// Lane-wise products with four canonical quadratic multipliers (re, im):
/// the result carries a factor 2^-32, which the caller's fixed multiplier
/// must have supplied as R.
#[inline(always)]
unsafe fn scale_canonical(x: Four, re: V, im: V) -> Four {
    scale_words(x, re, im, times_nr(im))
}

#[inline(always)]
unsafe fn add4(x: Four, y: Four) -> Four {
    std::array::from_fn(|i| add(x[i], y[i]))
}

/// One cubic element in all four lanes.
#[inline(always)]
unsafe fn broadcast(e: E) -> Four {
    let w = |v: u32| _mm256_set1_epi64x(v as i64);
    [w(e.0 .0), w(e.0 .1), w(e.1 .0), w(e.1 .1), w(e.2 .0), w(e.2 .1)]
}

/// C times a canonical quadratic word pair: C = 2 for BabyBear, 1 + z for
/// KoalaBear where (a + b z)(1 + z) = (a + NR b) + (a + b) z.
#[inline(always)]
unsafe fn times_c(re: V, im: V) -> (V, V) {
    if cfg!(feature = "baby") {
        (add(re, re), add(im, im))
    } else {
        (add(re, times_nr(im)), add(re, im))
    }
}

/// Lane-wise product of two canonical cubic operands, canonical result.
/// The base products (a + b z)(c + d z) = (ac + NR bd) + (ad + bc) z are
/// 64-bit pair sums below p 2^32; sums of pairs are trimmed before the
/// reduction, which leaves every word with a factor 2^-32 that one
/// Montgomery product with R^2 removes.
#[inline(always)]
unsafe fn mul_four(x: Four, y: Four) -> Four {
    let ynr = [times_nr(y[1]), times_nr(y[3]), times_nr(y[5])];
    let re = |i: usize, j: usize| pair(x[2 * i], y[2 * j], x[2 * i + 1], ynr[j]);
    let im = |i: usize, j: usize| pair(x[2 * i], y[2 * j + 1], x[2 * i + 1], y[2 * j]);
    let s = |a: V, b: V| trim(_mm256_add_epi64(a, b));
    let (c0r, c0i) = times_c(
        reduce(s(re(1, 2), re(2, 1))),
        reduce(s(im(1, 2), im(2, 1))),
    );
    let (c1r, c1i) = times_c(reduce(re(2, 2)), reduce(im(2, 2)));
    let z = [
        add(reduce(re(0, 0)), c0r),
        add(reduce(im(0, 0)), c0i),
        add(reduce(s(re(0, 1), re(1, 0))), c1r),
        add(reduce(s(im(0, 1), im(1, 0))), c1i),
        reduce(s(s(re(0, 2), re(1, 1)), re(2, 0))),
        reduce(s(s(im(0, 2), im(1, 1)), im(2, 0))),
    ];
    let w = Weight::new(F(R, 0));
    let zero = _mm256_setzero_si256();
    scale_words(z, splat(w.a), zero, zero)
}

/// Canonical roots omega^{i 2^b} minus one, as lane words, for the high
/// factors 1 + t (omega^{i 2^b} - 1).
#[inline(always)]
unsafe fn root_words(roots: &[F], idx: [usize; 4], b: usize) -> (V, V) {
    let mask = roots.len() - 1;
    let r = idx.map(|i| roots[(i << b) & mask]);
    (
        packed(r.map(|x| if x.0 == 0 { P - 1 } else { x.0 - 1 })),
        packed(r.map(|x| x.1)),
    )
}

/// The multilinear extension of the direction mask, fold::dir_eval, four
/// seeds per register: value_j = a_j^(j+2) prod_b (1 + s_b (a_j^(2^b) - 1)),
/// then sum_j value_j (1 + t a_j^(2^d)), times t (1 - t).
pub(crate) fn dir_eval_avx(z: &[E], t: E, point: &[E]) -> E {
    // SAFETY: AVX2 only; all words come from owned arrays.
    unsafe {
        let mats: Vec<(Matrix, Four)> = point
            .iter()
            .rev()
            .map(|&s| (matrix(s), broadcast(E::ONE - s)))
            .collect();
        let mt = matrix(t);
        let one = broadcast(E::ONE);
        let mut sum = [_mm256_setzero_si256(); 6];
        for (g, group) in z.chunks(4).enumerate() {
            let mut a = [E::ZERO; 4];
            a[..group.len()].copy_from_slice(group);
            let v0: [E; 4] = std::array::from_fn(|l| a[l].pow((4 * g + l + 2) as u64));
            let mut value = load(&v0);
            let mut power = load(&a);
            for (m, c) in &mats {
                let factor = add4(times(power, m), *c);
                value = mul_four(value, factor);
                power = mul_four(power, power);
            }
            sum = add4(sum, mul_four(value, add4(times(power, &mt), one)));
        }
        let mut rows = [E::ZERO; 4];
        store(&mut rows, sum);
        t * (E::ONE - t) * (rows[0] + rows[1] + rows[2] + rows[3])
    }
}

/// prod_b (1 - u_b + u_b x^(2^b)) over the point, for base-field x: the
/// multilinear extension of the geometric row (x^l)_l, four x per register.
pub(crate) fn geometric_eval_avx(xs: &[u32], point: &[E]) -> Vec<E> {
    // SAFETY: AVX2 only; all words come from owned arrays.
    unsafe {
        let mats: Vec<Matrix> = point.iter().rev().map(|&u| matrix(u * F(R, 0))).collect();
        let one = broadcast(E::ONE);
        let zero = _mm256_setzero_si256();
        let mut out = Vec::with_capacity(xs.len());
        for group in xs.chunks(4) {
            let mut x = [0u32; 4];
            x[..group.len()].copy_from_slice(group);
            let mut y = one;
            for m in &mats {
                let re = packed(x.map(|v| if v == 0 { P - 1 } else { v - 1 }));
                y = add4(y, scale_canonical(times(y, m), re, zero));
                x = x.map(|v| ((v as u64 * v as u64) % P as u64) as u32);
            }
            let mut rows = [E::ZERO; 4];
            store(&mut rows, y);
            out.extend_from_slice(&rows[..group.len()]);
        }
        out
    }
}


// F and E are repr(C) with no padding. Loads and stores are unaligned and
// bounded by an array of exactly 4*24=96 bytes. All inputs are little endian.
#[inline(always)]
unsafe fn load(x: &[E; 4]) -> Four {
    let p = x.as_ptr().cast::<V>();
    let a = _mm256_loadu_si256(p);
    let b = _mm256_loadu_si256(p.add(1));
    let c = _mm256_loadu_si256(p.add(2));
    let ab = _mm256_blend_epi32::<0xf0>(a, b);
    let ca = _mm256_permute2x128_si256::<0x21>(a, c);
    let bc = _mm256_blend_epi32::<0xf0>(b, c);
    let u = _mm256_blend_epi32::<0xcc>(ab, ca);
    let v = _mm256_unpacklo_epi64(_mm256_srli_si256::<8>(ab), bc);
    let w = _mm256_blend_epi32::<0xcc>(ca, bc);
    let mask = _mm256_set1_epi64x(u32::MAX as i64);
    [
        _mm256_and_si256(u, mask),
        _mm256_srli_epi64::<32>(u),
        _mm256_and_si256(v, mask),
        _mm256_srli_epi64::<32>(v),
        _mm256_and_si256(w, mask),
        _mm256_srli_epi64::<32>(w),
    ]
}

#[inline(always)]
unsafe fn store(dst: &mut [E; 4], x: Four) {
    let a = _mm256_or_si256(x[0], _mm256_slli_epi64::<32>(x[1]));
    let b = _mm256_or_si256(x[2], _mm256_slli_epi64::<32>(x[3]));
    let c = _mm256_or_si256(x[4], _mm256_slli_epi64::<32>(x[5]));
    let ab = _mm256_unpacklo_epi64(a, b);
    let ca = _mm256_unpacklo_epi64(c, _mm256_srli_si256::<8>(a));
    let bc = _mm256_unpackhi_epi64(b, c);
    let p = dst.as_mut_ptr().cast::<V>();
    _mm256_storeu_si256(p, _mm256_permute2x128_si256::<0x20>(ab, ca));
    _mm256_storeu_si256(p.add(1), _mm256_permute2x128_si256::<0x30>(bc, ab));
    _mm256_storeu_si256(p.add(2), _mm256_permute2x128_si256::<0x31>(ca, bc));
}

#[inline(always)]
unsafe fn gather(table: &[E], indices: [usize; 4]) -> Four {
    let rows = indices.map(|i| table[i & (table.len() - 1)]);
    let word = |x: F| std::mem::transmute::<F, i64>(x);
    let mut out = [_mm256_setzero_si256(); 6];
    for (j, words) in [rows.map(|x| x.0), rows.map(|x| x.1), rows.map(|x| x.2)]
        .into_iter()
        .enumerate()
    {
        let u = _mm256_setr_epi64x(
            word(words[0]),
            word(words[1]),
            word(words[2]),
            word(words[3]),
        );
        out[2 * j] = _mm256_and_si256(u, _mm256_set1_epi64x(u32::MAX as i64));
        out[2 * j + 1] = _mm256_srli_epi64::<32>(u);
    }
    out
}

/// For either branch, f=1+t*(s+branch-1). Compute x*f by applying
/// the same multiplication matrix to each row, then one F-scaling.
#[inline(always)]
unsafe fn step(x: Four, m: &Matrix, s: &[Weight], indices: [usize; 4]) -> Four {
    let w = indices.map(|i| {
        let mut w = s[i & (s.len() - 1)];
        let dec = if i & s.len() == 0 { R } else { 0 };
        let d = w.a.wrapping_sub(dec);
        w.a = d.min(d.wrapping_add(P));
        w
    });
    let delta = scale(times(x, m), w);
    std::array::from_fn(|j| add(x[j], delta[j]))
}

impl Code {
    pub(crate) fn eval_avx(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(ids.len(), eta.len());
        assert_eq!(point.len(), self.k.ilog2() as usize);
        assert!(self.b == 4 && self.d > 0 && self.slopes.len() >= 4);
        let q = point.len();
        let split = self.slopes.len() - 4;
        let mut table = vec![E::ZERO; self.n / 16];
        let t = point[q - 1];
        let u = point[q - 2];
        let v = t * u;
        let constants = [E::ONE - t - u + v, t - v, u - v, v];
        if self.matrix.is_some() {
            for (j, y) in table[..self.roots.len()].iter_mut().enumerate() {
                *y = self.base_eval(j, &constants);
            }
        } else {
            for (&r, y) in self.roots.iter().zip(&mut table) {
                *y = ((constants[3] * r + constants[2]) * r + constants[1]) * r + constants[0];
            }
        }
        // SAFETY: this module is compiled only for AVX2. Every vectorized
        // array access below uses a checked slice or a local array.
        unsafe {
            for (s, &t) in self.slopes[..split]
                .iter()
                .zip(point[4..q - 2].iter().rev())
            {
                let m = matrix(t);
                let (left, right) = table.split_at_mut(s.len());
                for ((l, r), w) in left
                    .chunks_exact_mut(4)
                    .zip(right.chunks_exact_mut(4))
                    .zip(s.chunks_exact(4))
                {
                    let x = load((&*l).try_into().unwrap());
                    let y = times(x, &m);
                    let z = scale(y, *<&[Weight; 4]>::try_from(w).unwrap());
                    let hi: Four = std::array::from_fn(|i| add(x[i], z[i]));
                    let lo: Four = std::array::from_fn(|i| sub(hi[i], y[i]));
                    store(l.try_into().unwrap(), lo);
                    store(r.try_into().unwrap(), hi);
                }
            }
            let high: [Matrix; 4] = std::array::from_fn(|i| matrix(point[i]));
            let mut scratch = Vec::new();
            let mut out = E::ZERO;
            for (&j, &e) in ids.iter().zip(eta) {
                assert!(j < self.n);
                let taps = self.tap_groups(j, &mut scratch);
                let mut sum = [_mm256_setzero_si256(); 6];
                // Two groups of four taps per iteration: their dependency
                // chains are independent and overlap in the pipeline.
                for pair in taps.chunks(8) {
                    let (g0, g1) = pair.split_at(pair.len().min(4));
                    let (t0, t1) = (padded(g0), padded(g1));
                    let (i0, i1) = (t0.map(|t| t.index as usize), t1.map(|t| t.index as usize));
                    let (mut y0, mut y1) = (gather(&table, i0), gather(&table, i1));
                    for (m, s) in high.iter().zip(self.slopes[split..].iter().rev()) {
                        y0 = step(y0, m, s, i0);
                        if !g1.is_empty() {
                            y1 = step(y1, m, s, i1);
                        }
                    }
                    let v = if g1.is_empty() {
                        scale(y0, t0.map(|t| t.c))
                    } else {
                        add4(scale(y0, t0.map(|t| t.c)), scale(y1, t1.map(|t| t.c)))
                    };
                    sum = add4(sum, v);
                }
                let mut rows = [E::ZERO; 4];
                store(&mut rows, sum);
                out += (rows[0] + rows[1] + rows[2] + rows[3]) * e;
            }
            out
        }
    }

    /// The taps of row j, zero-weight padded by the caller per group.
    fn tap_groups<'a>(&'a self, j: usize, scratch: &'a mut Vec<Tap>) -> &'a [Tap] {
        assert!(j < self.n);
        if let Some(source) = &self.source {
            scratch.clear();
            let mut t = Self::row_tape(source, j);
            scratch.extend((0..self.d).map(|_| Tap {
                index: t.index(self.n) as u32,
                c: Weight::new(t.base()),
            }));
            scratch
        } else {
            &self.mix[j * self.d..(j + 1) * self.d]
        }
    }

    /// Reed-Solomon mother with b = k. The factors from bit four up form
    /// the doubling table of eval_batch, built four entries per word with
    /// the stored twiddles; the four high factors 1 + t (omega^{i 2^b} - 1)
    /// are applied per tap from the canonical root table, the fixed
    /// multiplier t R supplying the Montgomery factor.
    pub(crate) fn eval_avx_rs(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(ids.len(), eta.len());
        assert_eq!(point.len(), self.k.ilog2() as usize);
        assert!(self.b == self.k && self.d > 0 && self.k >= 64 && self.matrix.is_none());
        let q = point.len();
        let f = self.n / self.k;
        assert!(f % 4 == 0 && self.roots.len() == self.n);
        let mut prod = vec![E::ONE; self.n / 16];
        let mut len = f;
        // SAFETY: as in eval_avx.
        unsafe {
            for (tw, &t) in self.tw.iter().zip(&point[..q - 4]) {
                assert_eq!(tw.len(), len);
                let m = matrix(t);
                let (left, right) = prod.split_at_mut(len);
                for ((l, r), w) in left
                    .chunks_exact_mut(4)
                    .zip(right.chunks_exact_mut(4))
                    .zip(tw.chunks_exact(4))
                {
                    let x = load((&*l).try_into().unwrap());
                    let v = times(x, &m);
                    let w = scale(v, *<&[Weight; 4]>::try_from(w).unwrap());
                    let mid: Four = std::array::from_fn(|i| sub(x[i], v[i]));
                    let lo: Four = std::array::from_fn(|i| add(mid[i], w[i]));
                    let hi: Four = std::array::from_fn(|i| sub(mid[i], w[i]));
                    store(l.try_into().unwrap(), lo);
                    store(r.try_into().unwrap(), hi);
                }
                len *= 2;
            }
            assert_eq!(len, prod.len());
            let high: [Matrix; 4] = std::array::from_fn(|b| matrix(point[q - 1 - b] * F(R, 0)));
            let mut scratch = Vec::new();
            let mut out = E::ZERO;
            for (&j, &e) in ids.iter().zip(eta) {
                let taps = self.tap_groups(j, &mut scratch);
                let mut sum = [_mm256_setzero_si256(); 6];
                // Two groups of four taps per iteration, as in eval_avx.
                for pair in taps.chunks(8) {
                    let (g0, g1) = pair.split_at(pair.len().min(4));
                    let (t0, t1) = (padded(g0), padded(g1));
                    let (i0, i1) = (t0.map(|t| t.index as usize), t1.map(|t| t.index as usize));
                    let (mut y0, mut y1) = (gather(&prod, i0), gather(&prod, i1));
                    for (b, m) in high.iter().enumerate() {
                        let (re0, im0) = root_words(&self.roots, i0, b);
                        y0 = add4(y0, scale_canonical(times(y0, m), re0, im0));
                        if !g1.is_empty() {
                            let (re1, im1) = root_words(&self.roots, i1, b);
                            y1 = add4(y1, scale_canonical(times(y1, m), re1, im1));
                        }
                    }
                    let v = if g1.is_empty() {
                        scale(y0, t0.map(|t| t.c))
                    } else {
                        add4(scale(y0, t0.map(|t| t.c)), scale(y1, t1.map(|t| t.c)))
                    };
                    sum = add4(sum, v);
                }
                let mut rows = [E::ZERO; 4];
                store(&mut rows, sum);
                out += (rows[0] + rows[1] + rows[2] + rows[3]) * e;
            }
            out
        }
    }
}

fn padded(group: &[Tap]) -> [Tap; 4] {
    if let Ok(full) = <&[Tap; 4]>::try_from(group) {
        *full
    } else {
        let mut tmp = [Tap {
            index: 0,
            c: Weight::new(F::ZERO),
        }; 4];
        tmp[..group.len()].copy_from_slice(group);
        tmp
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Tape;

    #[test]
    fn matrix_and_transpose() {
        let mut t = Tape::new(b"cs31/four-lanes");
        let near = F(P - 1, P - 1);
        let top = E(near, near, near);
        for i in 0..128 {
            let rows = [t.ext(), E::ZERO, top, t.ext()];
            let coeff = if i == 0 { top } else { t.ext() };
            let mut copy = [E::ZERO; 4];
            unsafe {
                store(&mut copy, load(&rows));
                assert_eq!(copy, rows);
                store(
                    &mut copy,
                    times(gather(&rows, [0, 1, 2, 3]), &matrix(coeff)),
                );
            }
            assert_eq!(copy, rows.map(|x| x * coeff));
        }
    }

    #[test]
    fn products_direction_and_geometric_match_scalar() {
        let mut t = Tape::new(b"cs31/four-products");
        let near = F(P - 1, P - 1);
        let top = E(near, near, near);
        for i in 0..64 {
            let x = [t.ext(), top, E::ZERO, t.ext()];
            let y = [t.ext(), top, t.ext(), E::ONE];
            let mut z = [E::ZERO; 4];
            unsafe { store(&mut z, mul_four(load(&x), load(&y))) };
            assert_eq!(z, std::array::from_fn(|l| x[l] * y[l]), "round {i}");
        }
        for (seeds, dims) in [(34, 13), (34, 10), (27, 7), (5, 6), (1, 3)] {
            let z = t.vector(seeds);
            let s = t.ext();
            let point = t.vector(dims);
            assert_eq!(dir_eval_avx(&z, s, &point), crate::fold::dir_eval_scalar(&z, s, &point));
        }
        for dims in [14, 16] {
            let point = t.vector(dims);
            let xs: Vec<u32> = (0..78).map(|_| t.base().0).collect();
            let want: Vec<E> = xs
                .iter()
                .map(|&x0| {
                    let (mut x, mut y) = (x0, E::ONE);
                    for &u in point.iter().rev() {
                        y = y * (E::ONE - u + u * F(x, 0));
                        x = ((x as u64 * x as u64) % P as u64) as u32;
                    }
                    y
                })
                .collect();
            assert_eq!(geometric_eval_avx(&xs, &point), want);
        }
    }

    #[test]
    fn rs_mother_queries_match_scalar() {
        for stage in [1, 2] {
            let mut t = Tape::new(b"cs31/eval-avx-rs");
            let mut lean_t = t.clone();
            let (n, d) = [(0, 0), (32768, 19), (8192, 15)][stage];
            let c = Code::mixed(stage, &mut t, false, n, d);
            let lean = Code::mixed(stage, &mut lean_t, true, n, d);
            let mut ids = vec![0, c.n - 1, 0, c.n / 3, c.n / 2];
            ids.extend((0..53).map(|_| t.index(c.n)));
            let eta = t.vector(ids.len());
            let dims = c.k.ilog2() as usize;
            for point in [t.vector(dims), vec![E::ONE; dims], vec![E::ZERO; dims]] {
                let direct = ids
                    .iter()
                    .zip(&eta)
                    .fold(E::ZERO, |a, (&j, &e)| a + e * c.eval(j, &point));
                assert_eq!(c.eval_avx_rs(&ids, &eta, &point), direct, "stage {stage}");
                assert_eq!(lean.eval_avx_rs(&ids, &eta, &point), direct, "lean stage {stage}");
                assert_eq!(c.eval_batch(&ids, &eta, &point), direct);
            }
        }
    }

    #[test]
    fn mixed_queries_match_scalar() {
        for stage in [1, 2] {
            let mut t = Tape::new(b"cs31/eval-avx");
            let mut lean_t = t.clone();
            let c = Code::build(stage, &mut t, false);
            let lean = Code::build(stage, &mut lean_t, true);
            let mut ids = vec![0, c.n - 1, 0, c.n / 3, c.n / 2];
            ids.extend((0..53).map(|_| t.index(c.n)));
            let eta = t.vector(ids.len());
            let dims = c.k.ilog2() as usize;
            for point in [t.vector(dims), vec![E::ONE; dims], vec![E::ZERO; dims]] {
                let direct = ids
                    .iter()
                    .zip(&eta)
                    .fold(E::ZERO, |a, (&j, &e)| a + e * c.eval(j, &point));
                assert_eq!(c.eval_avx(&ids, &eta, &point), direct);
                assert_eq!(lean.eval_avx(&ids, &eta, &point), direct);
            }
        }
    }
}
