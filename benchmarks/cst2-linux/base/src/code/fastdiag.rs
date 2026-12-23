//! Multiply triples of quadratic components by their per-element diagonal.
//! Four E's span three AVX2 registers, with Weight multiplicities 3+1,
//! 2+2 and 1+3. The scalar path covers any final one to three elements.
use super::{Weight, E};

#[inline]
pub(super) fn assign(dst: &mut [E], coeff: &[Weight]) {
    kernel::<false>(dst, E::ZERO, coeff);
}

#[inline]
pub(super) fn fill(dst: &mut [E], x: E, coeff: &[Weight]) {
    kernel::<true>(dst, x, coeff);
}

#[inline]
fn kernel<const FIXED: bool>(dst: &mut [E], x: E, coeff: &[Weight]) {
    assert_eq!(dst.len(), coeff.len());
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let (dst, coeff) = {
        let (out, end) = dst.as_chunks_mut::<4>();
        let (w, rem) = coeff.as_chunks::<4>();
        packed::run::<FIXED>(out, x, w);
        (end, rem)
    };
    for (v, &c) in dst.iter_mut().zip(coeff) {
        *v = (if FIXED { x } else { *v }) * c.get();
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod packed {
    use super::*;
    use crate::field::{F, P};
    use std::arch::x86_64::*;
    use std::mem::{offset_of, size_of};
    type V = __m256i;

    const _: () = {
        assert!(P < 1 << 31 && size_of::<F>() == 8 && size_of::<E>() == 24);
        assert!(size_of::<Weight>() == 12);
        assert!(
            offset_of!(Weight, a) == 0 && offset_of!(Weight, b) == 4 && offset_of!(Weight, nb) == 8
        );
    };

    #[inline(always)]
    unsafe fn mul(x: V, w: V, ab: V, nb: V) -> V {
        // Each u64 lane of a has a (low) and b (high), in Montgomery
        // representation. The low half of d gives NR*b in the same form.
        let a = _mm256_permutevar8x32_epi32(w, ab);
        let b = _mm256_srli_epi64::<32>(a);
        let d = _mm256_permutevar8x32_epi32(w, nb);
        let y = _mm256_srli_epi64::<32>(x);
        let r = _mm256_add_epi64(_mm256_mul_epu32(x, a), _mm256_mul_epu32(y, d));
        let i = _mm256_add_epi64(_mm256_mul_epu32(y, a), _mm256_mul_epu32(x, b));
        // 2p² < p*2^32. For both primes (2-p)p = 1 mod 2^32.
        // Each shifted quotient lies in (-p,p), with at most one correction.
        let p = _mm256_set1_epi32(P as i32);
        let inv = _mm256_set1_epi32(2u32.wrapping_sub(P) as i32);
        let red = |v| _mm256_sub_epi64(v, _mm256_mul_epu32(_mm256_mul_epu32(v, inv), p));
        let z = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(r)), red(i));
        _mm256_min_epu32(z, _mm256_add_epi32(z, p))
    }

    #[inline]
    pub(super) fn run<const FIXED: bool>(dst: &mut [[E; 4]], x: E, coeff: &[[Weight; 4]]) {
        // SAFETY: repr(C) F, E and Weight, with sizes and offsets checked
        // above. All unaligned accesses fit in one array of 4 E's (96 bytes)
        // or 4 weights (48 bytes). In particular, the loads of eight u32
        // words at 0,3,4 end at 7,10,11 respectively. No reads beyond rows.
        unsafe {
            let replicated = [x; 4];
            let src = replicated.as_ptr().cast::<V>();
            let a0 = _mm256_setr_epi32(0, 1, 0, 1, 0, 1, 3, 4);
            let d0 = _mm256_setr_epi32(2, 2, 2, 2, 2, 2, 5, 5);
            let a1 = _mm256_setr_epi32(0, 1, 0, 1, 3, 4, 3, 4);
            let d1 = _mm256_setr_epi32(2, 2, 2, 2, 5, 5, 5, 5);
            let a2 = _mm256_setr_epi32(2, 3, 5, 6, 5, 6, 5, 6);
            let d2 = _mm256_setr_epi32(4, 4, 7, 7, 7, 7, 7, 7);
            for (block, w) in dst.iter_mut().zip(coeff) {
                let out = block.as_mut_ptr().cast::<V>();
                let input = if FIXED { src } else { out.cast_const() };
                let wt = w.as_ptr().cast::<u32>();
                let lane = |j: usize, h: usize, a: V, d: V| {
                    let v = _mm256_loadu_si256(input.add(j));
                    let c = _mm256_loadu_si256(wt.add(h).cast());
                    _mm256_storeu_si256(out.add(j), mul(v, c, a, d));
                };
                lane(0, 0, a0, d0);
                lane(1, 3, a1, d1);
                lane(2, 4, a2, d2);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        field::{F, P},
        Tape,
    };
    #[test]
    fn diagonal_scale_matches_scalar() {
        let mut rng = Tape::new(b"fastdiag-lane-order");
        let max = F(P - 1, P - 1);
        for n in [
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 63, 128, 1024,
        ] {
            let mut x = rng.vector(n);
            let mut w = (0..n).map(|_| rng.base()).collect::<Vec<_>>();
            for (i, y) in w.iter_mut().enumerate().take(4) {
                *y = [F::ZERO, F::ONE, F(0, 1), max][i];
                x[i] = E(max, F(1, P - 1), max);
            }
            let table = w.iter().copied().map(Weight::new).collect::<Vec<_>>();
            let mut dst = x.clone();
            assign(&mut dst, &table);
            assert!(dst.iter().zip(&x).zip(&w).all(|((&a, &v), &c)| a == v * c));
            for z in [E::ZERO, E::ONE, E(max, max, max), rng.ext()] {
                fill(&mut dst, z, &table);
                assert!(dst.iter().zip(&w).all(|(&a, &c)| a == z * c));
            }
        }
    }
}
