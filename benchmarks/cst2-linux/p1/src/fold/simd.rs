#![allow(dead_code)]
//! AVX2 kernels shared with the four-table crate: the deferred-accumulation
//! products of two varying cubic operands behind reply and g3, and the
//! fixed-multiplier kernels (unused here: fold/packed.rs covers them).
//! AVX2 kernel for the direction vector. One 256-bit word holds four
//! canonical quadratic symbols; a state of three words holds the cubic
//! values of one geometric progression at four consecutive outputs, which
//! advance by the fourth power of the seed. Multipliers are fixed per seed
//! and kept in Montgomery form, so products of canonical inputs with them
//! are canonical after one reduction, exactly as in code/simd.rs.
use crate::field::{E, F, P};
use std::arch::x86_64::*;

const _: () = assert!(size_of::<F>() == 8 && size_of::<E>() == 24);

#[derive(Clone, Copy)]
pub(crate) struct Mont {
    a: u32,
    b: u32,
    nb: u32,
}
impl Mont {
    pub(crate) fn new(x: F) -> Self {
        let mont = |v: u32| (((v as u64) << 32) % P as u64) as u32;
        let b = mont(x.1);
        Mont {
            a: mont(x.0),
            b,
            nb: ((b as u64 * F::NR as u64) % P as u64) as u32,
        }
    }
}

/// A fixed cubic multiplier y: its coordinates and C times the last two,
/// so that (x0 + x1 u + x2 u^2) y needs only quadratic products with
/// precomputed weights.
#[derive(Clone, Copy)]
pub struct Step {
    w: [Mont; 5],
}
impl Step {
    pub fn new(y: E) -> Self {
        Step {
            w: [
                Mont::new(y.0),
                Mont::new(y.1),
                Mont::new(y.2),
                Mont::new(y.1 * E::C),
                Mont::new(y.2 * E::C),
            ],
        }
    }
}

#[inline(always)]
pub(crate) unsafe fn splat(v: u32) -> __m256i {
    _mm256_set1_epi32(v as i32)
}
#[inline(always)]
pub(crate) unsafe fn add(a: __m256i, b: __m256i) -> __m256i {
    let s = _mm256_add_epi32(a, b);
    _mm256_min_epu32(s, _mm256_sub_epi32(s, splat(P)))
}
#[inline(always)]
pub(crate) unsafe fn sub(a: __m256i, b: __m256i) -> __m256i {
    let s = _mm256_sub_epi32(a, b);
    _mm256_min_epu32(s, _mm256_add_epi32(s, splat(P)))
}
#[inline(always)]
pub(crate) unsafe fn red(x: __m256i) -> __m256i {
    let m = _mm256_mul_epu32(x, splat(2u32.wrapping_sub(P)));
    _mm256_sub_epi64(x, _mm256_mul_epu32(m, splat(P)))
}
// Partial sums stay in [0, p 2^32); two canonical products add less than
// 2 p^2 < p 2^32, so the sum fits u64 and one subtraction of p 2^32 restores
// the range. This is the accumulation of code/simd.rs.
#[inline(always)]
pub(crate) unsafe fn accumulate(sum: __m256i, x: __m256i, y: __m256i) -> __m256i {
    let bound = _mm256_set1_epi64x((P as i64) << 32);
    let v = _mm256_add_epi64(sum, _mm256_add_epi64(x, y));
    _mm256_min_epu32(v, _mm256_sub_epi32(v, bound))
}
// Add x * w to the real and imaginary accumulators of one coordinate.
#[inline(always)]
pub(crate) unsafe fn fma(x: __m256i, w: Mont, re: &mut __m256i, im: &mut __m256i) {
    let y = _mm256_srli_epi64::<32>(x);
    *re = accumulate(
        *re,
        _mm256_mul_epu32(x, splat(w.a)),
        _mm256_mul_epu32(y, splat(w.nb)),
    );
    *im = accumulate(
        *im,
        _mm256_mul_epu32(y, splat(w.a)),
        _mm256_mul_epu32(x, splat(w.b)),
    );
}
#[inline(always)]
pub(crate) unsafe fn finish(re: __m256i, im: __m256i) -> __m256i {
    let u = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(re)), red(im));
    _mm256_min_epu32(u, _mm256_add_epi32(u, splat(P)))
}

/// Lane-wise product of four cubic elements with the fixed multiplier:
/// (x0 + x1 u + x2 u^2)(y0 + y1 u + y2 u^2) with u^3 = C.
#[inline(always)]
pub(crate) unsafe fn times(x: [__m256i; 3], s: &Step) -> [__m256i; 3] {
    let [w0, w1, w2, cw1, cw2] = s.w;
    let z = _mm256_setzero_si256();
    let (mut r0, mut i0, mut r1, mut i1, mut r2, mut i2) = (z, z, z, z, z, z);
    fma(x[0], w0, &mut r0, &mut i0);
    fma(x[1], cw2, &mut r0, &mut i0);
    fma(x[2], cw1, &mut r0, &mut i0);
    fma(x[0], w1, &mut r1, &mut i1);
    fma(x[1], w0, &mut r1, &mut i1);
    fma(x[2], cw2, &mut r1, &mut i1);
    fma(x[0], w2, &mut r2, &mut i2);
    fma(x[1], w1, &mut r2, &mut i2);
    fma(x[2], w0, &mut r2, &mut i2);
    [finish(r0, i0), finish(r1, i1), finish(r2, i2)]
}

// --- AoS <-> SoA ----------------------------------------------------------
// An E vector is stored AoS. Four consecutive elements occupy three words
//   W0 = (e0.0 e0.1 e0.2 e1.0), W1 = (e1.1 e1.2 e2.0 e2.1), W2 = (e2.2 e3.0 e3.1 e3.2),
// each 64-bit lane one canonical quadratic symbol (real low, imaginary
// high). The kernels want component words
//   C0 = (e0.0 e1.0 e2.0 e3.0), C1 = (e0.1 e1.1 e2.1 e3.1), C2 = (e0.2 e1.2 e2.2 e3.2);
// to_soa and to_aos convert with three permutes and two blends per word.
#[inline(always)]
pub(crate) unsafe fn load3(p: *const E) -> [__m256i; 3] {
    let q = p.cast::<__m256i>();
    [
        _mm256_loadu_si256(q),
        _mm256_loadu_si256(q.add(1)),
        _mm256_loadu_si256(q.add(2)),
    ]
}
#[inline(always)]
pub(crate) unsafe fn store3(p: *mut E, w: [__m256i; 3]) {
    let q = p.cast::<__m256i>();
    _mm256_storeu_si256(q, w[0]);
    _mm256_storeu_si256(q.add(1), w[1]);
    _mm256_storeu_si256(q.add(2), w[2]);
}
#[inline(always)]
pub(crate) unsafe fn to_soa([w0, w1, w2]: [__m256i; 3]) -> [__m256i; 3] {
    let c0 = _mm256_blend_epi32::<0xC0>(
        _mm256_blend_epi32::<0x30>(
            _mm256_permute4x64_epi64::<12>(w0),
            _mm256_permute4x64_epi64::<32>(w1),
        ),
        _mm256_permute4x64_epi64::<64>(w2),
    );
    let c1 = _mm256_blend_epi32::<0xC0>(
        _mm256_blend_epi32::<0x3C>(
            _mm256_permute4x64_epi64::<1>(w0),
            _mm256_permute4x64_epi64::<48>(w1),
        ),
        _mm256_permute4x64_epi64::<128>(w2),
    );
    let c2 = _mm256_blend_epi32::<0xF0>(
        _mm256_blend_epi32::<0x0C>(
            _mm256_permute4x64_epi64::<2>(w0),
            _mm256_permute4x64_epi64::<4>(w1),
        ),
        _mm256_permute4x64_epi64::<192>(w2),
    );
    [c0, c1, c2]
}
#[inline(always)]
pub(crate) unsafe fn to_aos([c0, c1, c2]: [__m256i; 3]) -> [__m256i; 3] {
    let w0 = _mm256_blend_epi32::<0x30>(
        _mm256_blend_epi32::<0x0C>(
            _mm256_permute4x64_epi64::<64>(c0),
            _mm256_permute4x64_epi64::<0>(c1),
        ),
        _mm256_permute4x64_epi64::<0>(c2),
    );
    let w1 = _mm256_blend_epi32::<0x30>(
        _mm256_blend_epi32::<0x0C>(
            _mm256_permute4x64_epi64::<129>(c1),
            _mm256_permute4x64_epi64::<4>(c2),
        ),
        _mm256_permute4x64_epi64::<32>(c0),
    );
    let w2 = _mm256_blend_epi32::<0x30>(
        _mm256_blend_epi32::<0x0C>(
            _mm256_permute4x64_epi64::<194>(c2),
            _mm256_permute4x64_epi64::<12>(c0),
        ),
        _mm256_permute4x64_epi64::<48>(c1),
    );
    [w0, w1, w2]
}
// Element-wise sums and differences of four E in AoS form.
#[inline(always)]
unsafe fn add3(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 3] {
    [add(a[0], b[0]), add(a[1], b[1]), add(a[2], b[2])]
}
#[inline(always)]
unsafe fn sub3(a: [__m256i; 3], b: [__m256i; 3]) -> [__m256i; 3] {
    [sub(a[0], b[0]), sub(a[1], b[1]), sub(a[2], b[2])]
}

// --- products of two varying operands --------------------------------------

/// Lane-wise 32-bit multiplication by a constant below p (Shoup).
#[inline(always)]
unsafe fn scale_u32<const C: u32>(v: __m256i) -> __m256i {
    const fn shoup(c: u32) -> u32 {
        (((c as u64) << 32) / P as u64) as u32
    }
    let w = splat(C);
    let s = splat(const { shoup(C) });
    let p = splat(P);
    let ev = _mm256_mul_epu32(v, s);
    let od = _mm256_mul_epu32(_mm256_srli_epi64::<32>(v), s);
    let q = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(ev), od);
    let z = _mm256_sub_epi32(_mm256_mullo_epi32(v, w), _mm256_mullo_epi32(q, p));
    _mm256_min_epu32(z, _mm256_sub_epi32(z, p))
}
const _: () = assert!(if cfg!(feature = "baby") {
    E::C.0 == 2 && E::C.1 == 0
} else {
    E::C.0 == 1 && E::C.1 == 1
});
/// C times four quadratic symbols: for BabyBear C = 2; for KoalaBear
/// C = 1 + z, so (a + b z)(1 + z) = (a + NR b) + (a + b) z.
#[inline(always)]
unsafe fn times_c(v: __m256i) -> __m256i {
    if cfg!(feature = "baby") {
        scale_u32::<2>(v)
    } else {
        let nr = scale_u32::<{ F::NR }>(v);
        let re = add(v, _mm256_srli_epi64::<32>(nr));
        let im = add(v, _mm256_srli_epi64::<32>(v));
        _mm256_blend_epi32::<0xaa>(re, _mm256_slli_epi64::<32>(im))
    }
}

/// Deferred sums of lane-wise products of two varying cubic operands. For
/// every coordinate the base products a c, b d and a d + b c of the terms
/// (a + b z)(c + d z) are summed separately, each below p 2^32, so no
/// constant needs to be folded into an operand; NR and the Montgomery
/// factor are applied once at the end.
#[derive(Clone, Copy)]
pub(crate) struct Acc([[__m256i; 3]; 3]);
impl Acc {
    #[inline(always)]
    pub(crate) unsafe fn zero() -> Self {
        Acc([[_mm256_setzero_si256(); 3]; 3])
    }
    /// Add x y for four lanes of canonical SoA operands.
    #[inline(always)]
    pub(crate) unsafe fn mul_add(&mut self, x: [__m256i; 3], y: [__m256i; 3]) {
        let zero = _mm256_setzero_si256();
        let cy1 = times_c(y[1]);
        let cy2 = times_c(y[2]);
        // Coordinate c collects the pairs (x_i, y_j) with i + j = c mod 3,
        // the C-scaled y for i + j >= 3.
        let terms = [
            [(x[0], y[0]), (x[1], cy2), (x[2], cy1)],
            [(x[0], y[1]), (x[1], y[0]), (x[2], cy2)],
            [(x[0], y[2]), (x[1], y[1]), (x[2], y[0])],
        ];
        for (acc, t) in self.0.iter_mut().zip(terms) {
            let [(x0, y0), (x1, y1), (x2, y2)] = t;
            let hi = |v| _mm256_srli_epi64::<32>(v);
            let (xi0, xi1, xi2) = (hi(x0), hi(x1), hi(x2));
            let (yi0, yi1, yi2) = (hi(y0), hi(y1), hi(y2));
            let mul = |a, b| _mm256_mul_epu32(a, b);
            acc[0] = accumulate(acc[0], mul(x0, y0), mul(x1, y1));
            acc[0] = accumulate(acc[0], mul(x2, y2), zero);
            acc[1] = accumulate(acc[1], mul(xi0, yi0), mul(xi1, yi1));
            acc[1] = accumulate(acc[1], mul(xi2, yi2), zero);
            acc[2] = accumulate(acc[2], mul(x0, yi0), mul(xi0, y0));
            acc[2] = accumulate(acc[2], mul(x1, yi1), mul(xi1, y1));
            acc[2] = accumulate(acc[2], mul(x2, yi2), mul(xi2, y2));
        }
    }
    /// The canonical sum over the four lanes.
    pub(crate) unsafe fn total(self) -> E {
        const R: u64 = (1u64 << 32) % P as u64;
        let settle = |acc: __m256i| -> u64 {
            let u = _mm256_srli_epi64::<32>(red(acc));
            let u = _mm256_min_epu32(u, _mm256_add_epi32(u, splat(P)));
            lanes(u).iter().sum::<u64>() % P as u64
        };
        let coord = |[ac, bd, adbc]: [__m256i; 3]| {
            let re = (settle(ac) + F::NR as u64 * settle(bd)) % P as u64;
            let im = settle(adbc);
            F((re * R % P as u64) as u32, (im * R % P as u64) as u32)
        };
        E(coord(self.0[0]), coord(self.0[1]), coord(self.0[2]))
    }
}

// --- sumcheck kernels ------------------------------------------------------

/// g_0, g_2, g_4 of fold::reply over i in lo..hi, a range of length
/// divisible by four, for halves of length m.
pub(crate) fn reply_chunk(x: &[E], w: &[E], h: &[E], m: usize, lo: usize, hi: usize) -> [E; 3] {
    assert!((hi - lo) % 4 == 0 && hi <= m && x.len() >= 2 * m && w.len() >= 2 * m);
    assert!(h.is_empty() || h.len() >= 2 * m);
    // SAFETY: AVX2 enabled; every load reads four E inside the slices.
    unsafe {
        let (mut g0, mut g1, mut g2) = (Acc::zero(), Acc::zero(), Acc::zero());
        for i in (lo..hi).step_by(4) {
            let xl = load3(x.as_ptr().add(i));
            let xr = load3(x.as_ptr().add(i + m));
            let wl = load3(w.as_ptr().add(i));
            let wr = load3(w.as_ptr().add(i + m));
            let dx = to_soa(sub3(xr, xl));
            let dw = sub3(wr, wl);
            let xl = to_soa(xl);
            g0.mul_add(xl, to_soa(wl));
            if h.is_empty() {
                g1.mul_add(dx, to_soa(dw));
            } else {
                let hl = load3(h.as_ptr().add(i));
                let hh = load3(h.as_ptr().add(i + m));
                g1.mul_add(dx, to_soa(add3(dw, hl)));
                g1.mul_add(xl, to_soa(sub3(hh, hl)));
                g2.mul_add(dx, to_soa(hh));
            }
        }
        [g0.total(), g1.total(), E::ZERO - g2.total()]
    }
}

/// The cubic coefficient of fold::g3 over i in lo..hi.
pub(crate) fn g3_chunk(x: &[E], h: &[E], m: usize, lo: usize, hi: usize) -> E {
    assert!((hi - lo) % 4 == 0 && hi <= m && x.len() >= 2 * m && h.len() >= 2 * m);
    // SAFETY: as above.
    unsafe {
        let (mut pos, mut neg) = (Acc::zero(), Acc::zero());
        for i in (lo..hi).step_by(4) {
            let xl = load3(x.as_ptr().add(i));
            let xr = load3(x.as_ptr().add(i + m));
            let hl = load3(h.as_ptr().add(i));
            let hh = load3(h.as_ptr().add(i + m));
            pos.mul_add(to_soa(sub3(hh, hl)), to_soa(sub3(xr, xl)));
            neg.mul_add(to_soa(hh), to_soa(xl));
        }
        pos.total() - neg.total()
    }
}

/// One fold step on a chunk: xl += t (xr - xl), wl += t (wr - wl) and, when
/// masked, wl += a hl + b hh, for fixed multipliers t, a, b.
pub(crate) fn fold_chunk(
    xl: &mut [E],
    xr: &[E],
    wl: &mut [E],
    wr: &[E],
    h: Option<(&[E], &[E])>,
    t: &Step,
    a: &Step,
    b: &Step,
) {
    let n = xl.len();
    assert!(n % 4 == 0 && xr.len() == n && wl.len() == n && wr.len() == n);
    if let Some((hl, hh)) = h {
        assert!(hl.len() == n && hh.len() == n);
    }
    // SAFETY: AVX2 enabled; loads and stores stay inside the equal-length slices.
    unsafe {
        for i in (0..n).step_by(4) {
            let u = load3(xl.as_ptr().add(i));
            let v = load3(xr.as_ptr().add(i));
            let d = to_aos(times(to_soa(sub3(v, u)), t));
            store3(xl.as_mut_ptr().add(i), add3(u, d));
            let u = load3(wl.as_ptr().add(i));
            let v = load3(wr.as_ptr().add(i));
            let mut s = times(to_soa(sub3(v, u)), t);
            if let Some((hl, hh)) = h {
                let p = times(to_soa(load3(hl.as_ptr().add(i))), a);
                let q = times(to_soa(load3(hh.as_ptr().add(i))), b);
                for k in 0..3 {
                    s[k] = add(add(s[k], p[k]), q[k]);
                }
            }
            store3(wl.as_mut_ptr().add(i), add3(u, to_aos(s)));
        }
    }
}

#[inline(always)]
fn limb(f: F) -> i64 {
    (f.0 as u64 | ((f.1 as u64) << 32)) as i64
}
#[inline(always)]
pub(crate) unsafe fn pack(v: [E; 4]) -> [__m256i; 3] {
    [
        _mm256_setr_epi64x(limb(v[0].0), limb(v[1].0), limb(v[2].0), limb(v[3].0)),
        _mm256_setr_epi64x(limb(v[0].1), limb(v[1].1), limb(v[2].1), limb(v[3].1)),
        _mm256_setr_epi64x(limb(v[0].2), limb(v[1].2), limb(v[2].2), limb(v[3].2)),
    ]
}
#[inline(always)]
pub(crate) unsafe fn lanes(v: __m256i) -> [u64; 4] {
    let mut out = [0u64; 4];
    _mm256_storeu_si256(out.as_mut_ptr().cast(), v);
    out
}

/// Fill dst[i] with sum_j z_j^(offset + i + j) for i < dst.len(), a multiple
/// of four. steps[j] multiplies by z_j^4.
pub fn direction_chunk(z: &[E], steps: &[Step], offset: usize, dst: &mut [E]) {
    assert_eq!(z.len(), steps.len());
    assert_eq!(dst.len() % 4, 0);
    // SAFETY: AVX2 is enabled for this target. All loads and stores go
    // through owned arrays; no raw pointer escapes.
    unsafe {
        let mut state: Vec<[__m256i; 3]> = z
            .iter()
            .enumerate()
            .map(|(j, &v)| {
                let p0 = v.pow((offset + j) as u64);
                let p1 = p0 * v;
                let p2 = p1 * v;
                pack([p0, p1, p2, p2 * v])
            })
            .collect();
        for out in dst.chunks_exact_mut(4) {
            let mut acc = [_mm256_setzero_si256(); 3];
            for (st, step) in state.iter_mut().zip(steps) {
                for k in 0..3 {
                    acc[k] = add(acc[k], st[k]);
                }
                *st = times(*st, step);
            }
            let [a, b, c] = acc.map(|v| lanes(v));
            let f = |x: u64| F(x as u32, (x >> 32) as u32);
            for i in 0..4 {
                out[i] = E(f(a[i]), f(b[i]), f(c[i]));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn varying_products_match_scalar() {
        let mut state = 0x5851_f42d_4c95_7f2du64;
        let mut limb = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % P as u64) as u32
        };
        let top = F(P - 1, P - 1);
        let mut pool = vec![
            E::ZERO,
            E::ONE,
            E::ZERO - E::ONE,
            E(top, top, top),
            E(F(0, P - 1), top, F(P - 1, 0)),
            E(F(1, 0), F(0, 1), F(P - 1, 1)),
        ];
        for _ in 0..58 {
            pool.push(E(F(limb(), limb()), F(limb(), limb()), F(limb(), limb())));
        }
        // Lane-wise products, and a long accumulation of the extreme values.
        for (xs, ys) in pool.windows(4).zip(pool[1..].windows(4)) {
            let x: [E; 4] = xs.try_into().unwrap();
            let y: [E; 4] = ys.try_into().unwrap();
            let want = (0..4).fold(E::ZERO, |s, i| s + x[i] * y[i]);
            // SAFETY: AVX2 enabled for this target, arrays only.
            // pack already yields the component (SoA) words.
            let got = unsafe {
                let mut acc = Acc::zero();
                acc.mul_add(pack(x), pack(y));
                acc.total()
            };
            assert_eq!(got, want);
        }
        let x = [E(top, top, top); 4];
        let want = {
            let one = x[0] * x[0];
            (0..4 * 3000).fold(E::ZERO, |s, _| s + one)
        };
        let got = unsafe {
            let mut acc = Acc::zero();
            let v = pack(x);
            for _ in 0..3000 {
                acc.mul_add(v, v);
            }
            acc.total()
        };
        assert_eq!(got, want);
        unsafe {
            for quad in pool.windows(4) {
                let x: [E; 4] = quad.try_into().unwrap();
                let w = pack(x);
                let c: [E; 4] = x.map(|v| v * E::C);
                let scaled = [times_c(w[0]), times_c(w[1]), times_c(w[2])];
                let mut out = [E::ZERO; 4];
                store3(out.as_mut_ptr(), to_aos(scaled));
                assert_eq!(out, c);
            }
        }
    }

    #[test]
    fn fixed_multiplier_matches_scalar_products() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut limb = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % P as u64) as u32
        };
        let top = F(P - 1, P - 1);
        let mut pool = vec![
            E::ZERO,
            E::ONE,
            E::ZERO - E::ONE,
            E(top, top, top),
            E(F(0, P - 1), top, F(P - 1, 0)),
        ];
        for _ in 0..64 {
            pool.push(E(F(limb(), limb()), F(limb(), limb()), F(limb(), limb())));
        }
        for &y in &pool {
            let step = Step::new(y);
            for quad in pool.windows(4) {
                let x: [E; 4] = quad.try_into().unwrap();
                // SAFETY: AVX2 enabled for this target, arrays only.
                let got = unsafe {
                    let [a, b, c] = times(pack(x), &step).map(|v| lanes(v));
                    let f = |v: u64| F(v as u32, (v >> 32) as u32);
                    std::array::from_fn::<E, 4, _>(|i| E(f(a[i]), f(b[i]), f(c[i])))
                };
                assert_eq!(got, x.map(|v| v * y));
            }
        }
    }
}
