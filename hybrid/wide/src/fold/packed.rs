//! Fixed-multiplier AVX2 kernels for the geometric mask and multilinear folds.
//! The four-lane basis and carry handling agree with code/eval_avx.rs.
use crate::field::{E, F, P};
use rayon::prelude::*;
use std::arch::x86_64::*;

type V = __m256i;
type Four = [V; 6];
pub(super) type Matrix = [[u32; 6]; 6];
const _: () = assert!(size_of::<E>() == 24 && size_of::<F>() == 8 && P < (1 << 31));

fn mont(x: u32) -> u32 {
    (((x as u64) << 32) % P as u64) as u32
}

fn matrix(E(a, b, c): E) -> Matrix {
    let ca = c * E::C;
    let ba = b * E::C;
    let mut m = [[0; 6]; 6];
    for (r, row) in [[a, ca, ba], [b, a, ca], [c, b, a]].into_iter().enumerate() {
        for (i, F(x, y)) in row.into_iter().enumerate() {
            let u = mont(x);
            let v = mont(y);
            m[2 * r][2 * i] = u;
            m[2 * r][2 * i + 1] = ((F::NR as u64 * v as u64) % P as u64) as u32;
            m[2 * r + 1][2 * i] = v;
            m[2 * r + 1][2 * i + 1] = u;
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
        // Each pair is <2p2<pR. Thus each add before trim is <2pR<2^64.
        let v0 = pair(x[0], splat(a[0]), x[1], splat(a[1]));
        let v1 = pair(x[2], splat(a[2]), x[3], splat(a[3]));
        let v2 = pair(x[4], splat(a[4]), x[5], splat(a[5]));
        let acc = trim(_mm256_add_epi64(v0, v1));
        *dst = reduce(trim(_mm256_add_epi64(acc, v2)));
    }
    out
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
unsafe fn sum(a: Four, b: Four) -> Four {
    std::array::from_fn(|i| add(a[i], b[i]))
}
#[inline(always)]
unsafe fn diff(a: Four, b: Four) -> Four {
    std::array::from_fn(|i| sub(a[i], b[i]))
}

// The unreduced block sum is bounded by 64*(p-1), so one fold of its
// high bits by 2^31 = R (mod p) leaves <2^34. The next leaves <2p.
#[inline(always)]
unsafe fn canonical(x: V) -> V {
    let lo = _mm256_set1_epi64x(0x7fff_ffff);
    let mut y = x;
    for _ in 0..2 {
        let hi = _mm256_srli_epi64::<31>(y);
        let high = _mm256_mul_epu32(hi, splat((1u32 << 31) - P));
        y = _mm256_add_epi64(_mm256_and_si256(y, lo), high);
    }
    _mm256_min_epu32(y, _mm256_sub_epi32(y, splat(P)))
}

pub(super) fn direction(z: &[E], n: usize) -> Vec<E> {
    assert!(n % 4 == 0 && z.len() <= 64);
    let mut h = vec![E::ZERO; n];
    let step: Vec<_> = z
        .iter()
        .map(|&a| {
            let t = a * a;
            matrix(t * t)
        })
        .collect();
    let chunk = (n / (4 * rayon::current_num_threads()))
        .clamp(128, 1024)
        .next_multiple_of(4);
    h.par_chunks_mut(chunk).enumerate().for_each(|(b, dst)| {
        // Each register holds consecutive exponents. Advance four places
        // at once by multiplying by a^4. All accesses use checked blocks.
        let offset = b * chunk + 2;
        unsafe {
            let mut powers: Vec<Four> = z
                .iter()
                .enumerate()
                .map(|(j, &a)| {
                    let x = a.pow((offset + j) as u64);
                    let y = x * a;
                    let z = y * a;
                    load(&[x, y, z, z * a])
                })
                .collect();
            for group in dst.chunks_exact_mut(4) {
                let mut acc = [_mm256_setzero_si256(); 6];
                for (a, m) in powers.iter_mut().zip(&step) {
                    for j in 0..6 {
                        acc[j] = _mm256_add_epi64(acc[j], a[j])
                    }
                    *a = times(*a, m);
                }
                store(group.try_into().unwrap(), acc.map(|v| canonical(v)));
            }
        }
    });
    h
}

pub(super) fn fold_coeffs(t: E, a: E, b: E) -> [Matrix; 3] {
    [matrix(t), matrix(a), matrix(b)]
}

pub(super) fn fold_chunk(
    l: &mut [E],
    r: &mut [E],
    x: &[E],
    w: &[E],
    h: &[E],
    start: usize,
    coeffs: &[Matrix; 3],
) {
    let [mt, ma, mb] = coeffs;
    assert!(l.len() % 4 == 0 && l.len() == r.len());
    // SAFETY: AVX2 at compile time. The typed four-element blocks below
    // bound all loads and stores, and l and r cannot alias any source.
    unsafe {
        for i in (0..l.len()).step_by(4) {
            let old = load(l[i..i + 4].try_into().unwrap());
            let delta = diff(load(x[i..i + 4].try_into().unwrap()), old);
            let xx = sum(old, times(delta, mt));
            store((&mut l[i..i + 4]).try_into().unwrap(), xx);
            let old = load(r[i..i + 4].try_into().unwrap());
            let delta = diff(load(w[i..i + 4].try_into().unwrap()), old);
            let mut ww = sum(old, times(delta, mt));
            if !h.is_empty() {
                let a = i + start;
                let b = a + h.len() / 2;
                let left = times(load(h[a..a + 4].try_into().unwrap()), ma);
                let right = times(load(h[b..b + 4].try_into().unwrap()), mb);
                ww = sum(ww, sum(left, right));
            }
            store((&mut r[i..i + 4]).try_into().unwrap(), ww)
        }
    }
}

pub(super) fn expand(l: &mut [E], r: &mut [E], s: E) {
    let m = matrix(s);
    assert!(l.len() % 4 == 0 && l.len() == r.len());
    let apply = |(x, y): (&mut [E], &mut [E])| {
        for (a, b) in x.chunks_exact_mut(4).zip(y.chunks_exact_mut(4)) {
            // SAFETY: AVX2 and two disjoint checked four-element slices.
            unsafe {
                let u = load((&*a).try_into().unwrap());
                let v = times(u, &m);
                store(b.try_into().unwrap(), v);
                store(a.try_into().unwrap(), diff(u, v));
            }
        }
    };
    if l.len() >= 4096 {
        l.par_chunks_mut(super::GRAIN)
            .zip(r.par_chunks_mut(super::GRAIN))
            .for_each(apply);
    } else {
        apply((l, r))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_direction_entries() {
        let mut x: Vec<E> = (1..=64)
            .map(|i| E(F(i, i + 2), F(i + 3, i + 43), F(i + 38, i + 67)))
            .collect();
        let t = F(P - 1, P - 1);
        x[..4].copy_from_slice(&[E::ZERO, E::ONE, E::ZERO - E::ONE, E(t, t, t)]);
        for (count, n) in [(0, 128), (27, 512), (34, 4096), (34, 32768), (64, 2308)] {
            assert_eq!(
                direction(&x[..count], n),
                super::super::scalar_direction(&x[..count], n)
            );
        }
        let z = vec![E::ZERO - E::ONE; 64];
        assert_eq!(direction(&z, 132), super::super::scalar_direction(&z, 132));
    }
}
