//! Short products for the verifier. All inputs are canonical.
use crate::field::{E, F, P};
fn ext([a, b, c, d, e, f]: [u32; 6]) -> E {
    E(F(a, b), F(c, d), F(e, f))
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn dot<const N: usize>(row: &[u32; N], b: &[u32; N]) -> u32 {
    use std::arch::x86_64::*;
    const {
        assert!(N == 32 || N == 64);
    }
    // SAFETY: unaligned loads are inside 16-word chunks, with AVX2 enabled.
    unsafe {
        let mut lo = _mm256_setzero_si256();
        let mut hi = lo;
        let mask = _mm256_set1_epi64x(u32::MAX as i64);
        let n = N;
        for (src, tw) in row[..n].chunks_exact(16).zip(b.chunks_exact(16)) {
            let a0 = _mm256_loadu_si256(src.as_ptr().cast());
            let a1 = _mm256_loadu_si256(src.as_ptr().add(8).cast());
            let u = _mm256_loadu_si256(tw.as_ptr().cast());
            let v = _mm256_loadu_si256(tw.as_ptr().add(8).cast());
            let m0 = _mm256_mul_epu32(a0, u);
            let m1 = _mm256_mul_epu32(a1, v);
            let m2 = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a0), _mm256_srli_epi64::<32>(u));
            let m3 = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a1), _mm256_srli_epi64::<32>(v));
            let c = _mm256_add_epi64(_mm256_add_epi64(m0, m1), _mm256_add_epi64(m2, m3));
            // Four 31-bit products fit in u64. Sum the two halves of
            // each partial result separately to preserve all carries.
            lo = _mm256_add_epi64(lo, _mm256_and_si256(c, mask));
            hi = _mm256_add_epi64(hi, _mm256_srli_epi64::<32>(c));
        }
        let hsum = |v: __m256i| {
            let a = _mm_add_epi64(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v));
            _mm_cvtsi128_si64(_mm_add_epi64(a, _mm_srli_si128::<8>(a))) as u64
        };

        // At most 16 partial sums of halves. Fold carry above bit 63.
        let h = hsum(hi);
        const R: u64 = ((1u128 << 64) % P as u128) as u64;
        ((hsum(lo) + (h & 0xffff_ffff) * ((1u64 << 32) % P as u64) + (h >> 32) * R) % P as u64)
            as u32
    }
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
fn dot<const N: usize>(x: &[u32; N], y: &[u32; N]) -> u32 {
    let s = x
        .iter()
        .zip(y)
        .fold(0u128, |s, (&a, &b)| s + (a as u64 * b as u64) as u128);
    (s % P as u128) as u32
}

/// Precompute the six rows of the linear map common to all leaves.
/// Each (a,b) times (x,y) gives (ax + NR*by,bx + ay).
pub(crate) fn project(data: &[&[u8]], weights: &[E]) -> Option<Vec<E>> {
    if weights.len() != 32 {
        return None;
    }
    let mut rows = [[0u32; 64]; 6];
    for (j, &E(a, b, c)) in weights.iter().enumerate() {
        for (k, F(x, y)) in [a, b, c].into_iter().enumerate() {
            rows[2 * k][2 * j] = x;
            rows[2 * k][2 * j + 1] = (F::NR as u64 * y as u64 % P as u64) as u32;
            rows[2 * k + 1][2 * j] = y;
            rows[2 * k + 1][2 * j + 1] = x;
        }
    }
    data.iter()
        .map(|row| {
            if row.len() != 256 {
                return None;
            }
            let x: [u32; 64] = std::array::from_fn(|j| {
                u32::from_le_bytes(row[4 * j..4 * j + 4].try_into().unwrap())
            });
            if x.iter().copied().max()? >= P {
                return None;
            }
            Some(ext(std::array::from_fn(|k| dot(&x, &rows[k]))))
        })
        .collect()
}
pub(crate) struct BaseWeights([[u32; 32]; 6]);
impl BaseWeights {
    pub(crate) fn new(theta: &[E]) -> Self {
        assert_eq!(theta.len(), 32);
        let mut rows = [[0u32; 32]; 6];
        for (j, &E(F(a, b), F(c, d), F(e, f))) in theta.iter().enumerate() {
            for (k, x) in [a, b, c, d, e, f].into_iter().enumerate() {
                rows[k][j] = x;
            }
        }
        Self(rows)
    }
    pub(crate) fn apply(&self, words: &[u32; 32]) -> E {
        ext(std::array::from_fn(|j| dot(words, &self.0[j])))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn short_products_match_tower_arithmetic() {
        let mut t = crate::Tape::new(b"cst2/verify/short");
        let mut data = [0u8; 256];
        for trial in 0..32 {
            let w = if trial == 0 {
                vec![E(F(P - 1, P - 1), F(P - 1, P - 1), F(P - 1, P - 1)); 32]
            } else {
                t.vector(32)
            };
            let mut row = [0u32; 32];
            let mut want = E::ZERO;
            let mut base = E::ZERO;
            for i in 0..32 {
                let a = if trial == 0 {
                    F(P - 1, P - 1)
                } else {
                    t.base()
                };
                a.store_at(&mut data[i * 8..]);
                want += w[i] * a;
                row[i] = a.1;
                base += w[i] * F(a.1, 0);
            }
            assert_eq!(project(&[&data, &data], &w), Some(vec![want, want]));
            assert_eq!(BaseWeights::new(&w).apply(&row), base);
            data[trial * 8..trial * 8 + 4].copy_from_slice(&P.to_le_bytes());
            assert!(project(&[&data], &w).is_none());
            assert!(project(&[&data[..255]], &w).is_none());
        }
    }
}
