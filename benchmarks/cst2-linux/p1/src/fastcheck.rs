//! Authenticated tail queries. Every drawn position is checked, including repeats.
use crate::field::{F, P};
const ROWS: usize = 96;
const K: usize = 1024;
const MU: usize = 32;
#[inline(always)]
fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P as u64) as u32
}
#[inline(always)]
fn fold(n: u128) -> u32 {
    // Sums used below contain at most 4096 products of two 31-bit residues.
    const R: u64 = (1u64 << 62) % P as u64;
    (((n as u64 & ((1u64 << 62) - 1)) + (n >> 62) as u64 * R) % P as u64) as u32
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod fast {
    use super::*;
    use std::arch::x86_64::*;
    #[derive(Clone, Copy)]
    pub(super) struct Pair(__m256i, __m256i);
    #[cfg(test)]
    pub(super) fn constant_for_test(a: u32) -> Pair {
        // SAFETY: compile-time AVX2.
        let v = unsafe { _mm256_set1_epi32(a as i32) };
        Pair(v, v)
    }
    pub(super) fn prepare(p: &mut [u32], x: u32, b: &mut [Pair]) -> u32 {
        let plen = p.len();
        let x2 = mul(x, x);
        let x4 = mul(x2, x2);
        let a = mul(x2, x);
        let s = mul(x4, x4);
        // Shoup multiplication by x^8. For a residue below P, the estimated
        // quotient misses by at most one, so the remainder fits in 32 bits.
        let h = (((s as u64) << 32) / P as u64) as u32;
        // SAFETY: vectors store eight contiguous u32 values. Each destination
        // is a full eight-word chunk and the AVX2 feature is enabled.
        unsafe {
            let w = _mm256_set1_epi32(s as i32);
            let hi = _mm256_set1_epi32(h as i32);
            let prime = _mm256_set1_epi32(P as i32);
            let seq = [1, x, x2, a, x4, mul(x4, x), mul(x4, x2), mul(x4, a)];
            let mut v = _mm256_loadu_si256(seq.as_ptr().cast());
            for (dst, tw) in p.chunks_exact_mut(8).zip(b) {
                _mm256_storeu_si256(dst.as_mut_ptr().cast(), v);
                let odd = _mm256_srli_epi64::<32>(v);
                *tw = Pair(v, odd);
                let ev = _mm256_mul_epu32(v, hi);
                let od = _mm256_mul_epu32(odd, hi);
                let q = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(ev), od);
                let z = _mm256_sub_epi32(_mm256_mullo_epi32(v, w), _mm256_mullo_epi32(q, prime));
                v = _mm256_min_epu32(z, _mm256_sub_epi32(z, prime));
            }
            debug_assert_eq!(mul(p[plen - 1], x), _mm256_extract_epi32::<0>(v) as u32);
            _mm256_extract_epi32::<0>(v) as u32
        }
    }
    pub(super) fn pairs(n: usize) -> Vec<Pair> {
        // SAFETY: compile-time AVX2.
        let t = unsafe { _mm256_setzero_si256() };
        vec![Pair(t, t); n / 8]
    }
    #[inline(always)]
    pub(super) fn dot(row: &[u32], p: &[u32], b: &[Pair]) -> u32 {
        debug_assert!(p.len() >= row.len() && row.len() <= 4096);
        // SAFETY: each src chunk has sixteen u32 entries, sufficient for
        // two unaligned AVX2 loads at offsets 0 and 8.
        unsafe {
            let mut lo = _mm256_setzero_si256();
            let mut hi = lo;
            let mask = _mm256_set1_epi64x(u32::MAX as i64);
            let mut n = row.len() & !15;
            for (src, tw) in row[..n].chunks_exact(16).zip(b.chunks_exact(2)) {
                let a0 = _mm256_loadu_si256(src.as_ptr().cast());
                let a1 = _mm256_loadu_si256(src.as_ptr().add(8).cast());
                let m0 = _mm256_mul_epu32(a0, tw[0].0);
                let m1 = _mm256_mul_epu32(a1, tw[1].0);
                let m2 = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a0), tw[0].1);
                let m3 = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a1), tw[1].1);
                let c = _mm256_add_epi64(_mm256_add_epi64(m0, m1), _mm256_add_epi64(m2, m3));
                // Four 31-bit products fit in u64. Sum the two halves of
                // each partial result separately to preserve all carries.
                lo = _mm256_add_epi64(lo, _mm256_and_si256(c, mask));
                hi = _mm256_add_epi64(hi, _mm256_srli_epi64::<32>(c));
            }
            if row.len() - n >= 8 {
                // SAFETY: the additional vector ends at n+8 within row.
                let a = _mm256_loadu_si256(row.as_ptr().add(n).cast());
                let m0 = _mm256_mul_epu32(a, b[n / 8].0);
                let m1 = _mm256_mul_epu32(_mm256_srli_epi64::<32>(a), b[n / 8].1);
                let c = _mm256_add_epi64(m0, m1);
                lo = _mm256_add_epi64(lo, _mm256_and_si256(c, mask));
                hi = _mm256_add_epi64(hi, _mm256_srli_epi64::<32>(c));
                n += 8;
            }
            let hsum = |v: __m256i| {
                let a = _mm_add_epi64(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v));
                _mm_cvtsi128_si64(_mm_add_epi64(a, _mm_srli_si128::<8>(a))) as u64
            };
            let mut sum = ((hsum(hi) as u128) << 32) + hsum(lo) as u128;
            for (&x, &y) in row[n..].iter().zip(&p[n..]) {
                sum += (x as u64 * y as u64) as u128;
            }
            fold(sum)
        }
    }
    // Two independent 8-word streams start at 1 and x^8. Both advance
    // by x^16, halving the dependency chain of the Shoup recurrence above.
    pub(super) fn prepare_pair(p: &mut [u32], x: u32, b: &mut [Pair]) -> u32 {
        assert!(matches!(p.len(), 232 | 272 | 360) && b.len() * 8 == p.len());
        let x2 = mul(x, x);
        let x3 = mul(x2, x);
        let x4 = mul(x2, x2);
        let x8 = mul(x4, x4);
        let s = mul(x8, x8);
        let h = (((s as u64) << 32) / P as u64) as u32;
        let a = [1, x, x2, x3, x4, mul(x4, x), mul(x4, x2), mul(x4, x3)];
        let c = a.map(|v| mul(v, x8));
        // SAFETY: both initial arrays contain eight u32s. Each full group
        // stores 16 words. Lengths 232 and 360 each have a final octet.
        unsafe {
            let w = _mm256_set1_epi32(s as i32);
            let hi = _mm256_set1_epi32(h as i32);
            let prime = _mm256_set1_epi32(P as i32);
            let mut even = _mm256_loadu_si256(a.as_ptr().cast());
            let mut odd = _mm256_loadu_si256(c.as_ptr().cast());
            let next = |v: __m256i, o: __m256i| {
                let ev = _mm256_mul_epu32(v, hi);
                let od = _mm256_mul_epu32(o, hi);
                let q = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(ev), od);
                let z = _mm256_sub_epi32(_mm256_mullo_epi32(v, w), _mm256_mullo_epi32(q, prime));
                _mm256_min_epu32(z, _mm256_sub_epi32(z, prime))
            };
            for (dst, tw) in p.chunks_exact_mut(16).zip(b.chunks_exact_mut(2)) {
                _mm256_storeu_si256(dst.as_mut_ptr().cast(), even);
                _mm256_storeu_si256(dst.as_mut_ptr().add(8).cast(), odd);
                tw[0] = Pair(even, _mm256_srli_epi64::<32>(even));
                tw[1] = Pair(odd, _mm256_srli_epi64::<32>(odd));
                even = next(even, tw[0].1);
                odd = next(odd, tw[1].1);
            }
            if p.len() % 16 != 0 {
                _mm256_storeu_si256(p.as_mut_ptr().add(p.len() - 8).cast(), even);
                b[b.len() - 1] = Pair(even, _mm256_srli_epi64::<32>(even));
                even = odd;
            }
            _mm256_extract_epi32::<0>(even) as u32
        }
    }
    pub(super) fn set_weights(out: &mut [Pair], a: &[u32]) {
        // SAFETY: load eight u32 words per exact chunk, unaligned.
        unsafe {
            for (o, x) in out.iter_mut().zip(a.chunks_exact(8)) {
                let w = _mm256_loadu_si256(x.as_ptr().cast());
                *o = Pair(w, _mm256_srli_epi64::<32>(w));
            }
        }
    }
    #[inline(always)]
    pub(super) fn rows<const B: usize, const C: usize, const W: usize>(
        row: &[u32; B],
        tw: &[&[Pair; W]; C],
    ) -> [u32; C] {
        const {
            assert!((B == 227 || B == 272 || B == 360) && W == B.div_ceil(8));
        }
        // SAFETY: the loop reads 16 words before advancing by 16. The
        // remainder is either empty, eight words, or exactly three for P1.
        unsafe {
            let mut lo = [_mm256_setzero_si256(); C];
            let mut hi = lo;
            let mask = _mm256_set1_epi64x(u32::MAX as i64);
            let mut i = 0;
            while i + 16 <= B {
                let a0 = _mm256_loadu_si256(row.as_ptr().add(i).cast());
                let a1 = _mm256_loadu_si256(row.as_ptr().add(i + 8).cast());
                let b0 = _mm256_srli_epi64::<32>(a0);
                let b1 = _mm256_srli_epi64::<32>(a1);
                for h in 0..C {
                    let m0 = _mm256_mul_epu32(a0, tw[h][i / 8].0);
                    let m1 = _mm256_mul_epu32(a1, tw[h][i / 8 + 1].0);
                    let m2 = _mm256_mul_epu32(b0, tw[h][i / 8].1);
                    let m3 = _mm256_mul_epu32(b1, tw[h][i / 8 + 1].1);
                    let c = _mm256_add_epi64(_mm256_add_epi64(m0, m1), _mm256_add_epi64(m2, m3));
                    lo[h] = _mm256_add_epi64(lo[h], _mm256_and_si256(c, mask));
                    hi[h] = _mm256_add_epi64(hi[h], _mm256_srli_epi64::<32>(c));
                }
                i += 16;
            }
            if i < B {
                let a = if B == 227 {
                    // Only lanes 0..3 are loaded. In particular, the last
                    // row requires no adjacent allocation or dummy randomness.
                    let active = _mm256_setr_epi32(-1, -1, -1, 0, 0, 0, 0, 0);
                    _mm256_maskload_epi32(row.as_ptr().add(i).cast(), active)
                } else {
                    _mm256_loadu_si256(row.as_ptr().add(i).cast())
                };
                let b = _mm256_srli_epi64::<32>(a);
                for h in 0..C {
                    let m0 = _mm256_mul_epu32(a, tw[h][i / 8].0);
                    let m1 = _mm256_mul_epu32(b, tw[h][i / 8].1);
                    let c = _mm256_add_epi64(m0, m1);
                    lo[h] = _mm256_add_epi64(lo[h], _mm256_and_si256(c, mask));
                    hi[h] = _mm256_add_epi64(hi[h], _mm256_srli_epi64::<32>(c));
                }
            }
            let hsum = |v: __m256i| {
                let a = _mm_add_epi64(_mm256_castsi256_si128(v), _mm256_extracti128_si256::<1>(v));
                _mm_cvtsi128_si64(_mm_add_epi64(a, _mm_srli_si128::<8>(a))) as u64
            };
            // Per lane, each group adds four products below 2^62 and
            // therefore fits in u64. After splitting into halves, each
            // accumulator is below 23*2^32. Replace 2^32 and 2^64 by
            // their residues. R < 2^28 for both primes, hence summing
            // all four lanes costs < 4*(23*2^32 + 2^60 + 23*2^31) < 2^63.
            std::array::from_fn(|h| {
                const R: i64 = ((1u64 << 32) % (P as u64)) as i64;
                const R2: i64 = ((1u128 << 64) % (P as u128)) as i64;
                let a = _mm256_mul_epu32(hi[h], _mm256_set1_epi64x(R));
                let b = _mm256_mul_epu32(_mm256_srli_epi64::<32>(hi[h]), _mm256_set1_epi64x(R2));
                let sum = hsum(_mm256_add_epi64(lo[h], _mm256_add_epi64(a, b)));
                (sum % P as u64) as u32
            })
        }
    }
}

/// Three base-64 windows of the same 2^17-th root used in both RS heads
/// and the two nested tail domains. This static table depends only on P.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
pub(crate) fn power17(index: usize) -> u32 {
    const T: [[u32; 64]; 3] = {
        let mut table = [[1u32; 64]; 3];
        let mut w = F(F::GEN, 0).pow((P as u64 - 1) >> 17).0;
        let mut i = 0;
        while i < 3 {
            let mut j = 1;
            while j < 64 {
                table[i][j] = (table[i][j - 1] as u64 * w as u64 % P as u64) as u32;
                j += 1;
            }
            w = (table[i][63] as u64 * w as u64 % P as u64) as u32;
            i += 1;
        }
        table
    };
    assert!(index < (1 << 17));
    mul(
        mul(T[0][index & 63], T[1][(index >> 6) & 63]),
        T[2][index >> 12],
    )
}

/// The first multipliers are ROWS consecutive degree-(r-1) blocks.
/// The second ones are ROWS blocks of six powers of X^32.
pub(crate) fn columns(
    ids: &[usize],
    leaves: &[&[u8]],
    z: &[u32],
    g1: &[u32],
    l: &[u32],
    g2: &[u32],
    n: usize,
) -> bool {
    let r = z.len() / ROWS;
    if ids.is_empty()
        || ids.len() != leaves.len()
        || !n.is_power_of_two()
        || n > P as usize
        || (P as usize - 1) % n != 0
        || !(1..=4096).contains(&r)
        || z.len() != ROWS * r
        || g1.len() != K + r - 1
        || l.len() != ROWS * 6
        || g2.len() != K + 5 * MU
        || [z, g1, l, g2]
            .iter()
            .any(|r| r.iter().copied().max().unwrap_or(0) >= P)
    {
        return false;
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if !cfg!(feature = "legacy-field") && n <= 1 << 17 {
        match z.len() / ROWS {
            227 => return columns_inner::<227, 232, 2, 29>(ids, leaves, z, g1, l, g2, n),
            272 => return columns_inner::<272, 272, 2, 34>(ids, leaves, z, g1, l, g2, n),
            360 => return columns_inner::<360, 360, 2, 45>(ids, leaves, z, g1, l, g2, n),
            _ => {}
        }
    }
    columns_v3(ids, leaves, z, g1, l, g2, n)
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
fn columns_inner<const N: usize, const PLEN: usize, const C: usize, const W: usize>(
    ids: &[usize],
    leaves: &[&[u8]],
    z: &[u32],
    g1: &[u32],
    l: &[u32],
    g2: &[u32],
    n: usize,
) -> bool {
    let shift = 17 - n.trailing_zeros();
    // Only the local power table is rounded up, never the transcript.
    const {
        assert!(PLEN == 8 * W && W == N.div_ceil(8));
    }
    let mut p = [[1u32; PLEN]; C];
    let mut tw: [Vec<fast::Pair>; C] = std::array::from_fn(|_| fast::pairs(PLEN));
    // Transpose l once. For each authenticated column y at x the second
    // identity becomes sum_j x^(32j) dot(l[:,j], y). Keep both identities
    // separate, even for repeated query indices.
    let mut cols = [[0u32; ROWS]; 6];
    for (i, a) in l.chunks_exact(6).enumerate() {
        for j in 0..6 {
            cols[j][i] = a[j];
        }
    }
    let mut yy = fast::pairs(ROWS);
    for (ids, leaves) in ids.chunks(C).zip(leaves.chunks(C)) {
        let mut expected = [[0; 2]; C];
        for h in 0..ids.len() {
            if ids[h] >= n || leaves[h].len() != ROWS * 4 {
                return false;
            }
            let x = power17(ids[h] << shift);
            let step = fast::prepare_pair(&mut p[h], x, &mut tw[h]);
            let eval = |a: &[u32]| {
                a.chunks(PLEN).rev().fold(0u32, |s, b| {
                    let v = mul(s, step) + fast::dot(b, &p[h], &tw[h]);
                    v.min(v.wrapping_sub(P))
                })
            };
            expected[h] = [eval(g1), eval(g2)];
        }
        // Each row of z is loaded once per query pair. For an odd count
        // the last pair has an unused slot, never included in either check.
        let mut values = [[0u32; ROWS]; C];
        let powers: [&[fast::Pair; W]; C] =
            std::array::from_fn(|j| tw[j].as_slice().try_into().unwrap());
        for (i, row) in z.chunks_exact(N).enumerate() {
            let v = fast::rows::<N, C, W>(row.try_into().unwrap(), &powers);
            for h in 0..C {
                values[h][i] = v[h];
            }
        }
        for h in 0..ids.len() {
            let leaf = leaves[h];
            let y: [u32; ROWS] = std::array::from_fn(|i| {
                u32::from_le_bytes(leaf[4 * i..4 * i + 4].try_into().unwrap())
            });
            if y.iter().copied().max().unwrap() >= P {
                return false;
            }
            fast::set_weights(&mut yy, &y);
            let a = fast::dot(&values[h], &y, &yy);
            let b = fold(
                cols.iter()
                    .enumerate()
                    .map(|(i, row)| (fast::dot(row, &y, &yy) as u64 * p[h][i * MU] as u64) as u128)
                    .sum(),
            );
            if [a, b] != expected[h] {
                return false;
            }
        }
    }
    true
}

fn columns_v3(
    ids: &[usize],
    leaves: &[&[u8]],
    z: &[u32],
    g1: &[u32],
    l: &[u32],
    g2: &[u32],
    n: usize,
) -> bool {
    let r = z.len() / ROWS;
    let w = F(F::GEN, 0).pow((P as u64 - 1) / n as u64);
    // prepare() generates eight powers per AVX2 lane group. At length 360
    // the final group uses dot()'s eight-word path, without a padded row.
    let plen = (r.max(5 * MU + 1) + 7) & !7;
    let mut p = vec![1u32; plen];
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let mut tw = fast::pairs(plen);
    for (&j, &leaf) in ids.iter().zip(leaves) {
        if j >= n || leaf.len() != ROWS * 4 {
            return false;
        }
        let x = w.pow(j as u64).0;
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        let step = fast::prepare(&mut p, x, &mut tw);
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        let step = {
            for i in 1..plen {
                p[i] = mul(x, p[i - 1]);
            }
            mul(x, p[plen - 1])
        };
        let dot = |a: &[u32]| {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                fast::dot(a, &p, &tw)
            }
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            {
                fold(
                    a.iter()
                        .zip(&p)
                        .map(|(&x, &y)| (x as u64 * y as u64) as u128)
                        .sum(),
                )
            }
        };
        let eval = |a: &[u32]| {
            a.chunks(plen).rev().fold(0u32, |s, b| {
                let v = mul(s, step) + dot(b);
                v.min(v.wrapping_sub(P))
            })
        };
        let mut a = 0u128;
        let mut b = 0u128;
        for ((bytes, row), q) in leaf
            .chunks_exact(4)
            .zip(z.chunks_exact(r))
            .zip(l.chunks_exact(6))
        {
            let y = u32::from_le_bytes(bytes.try_into().unwrap());
            if y >= P {
                return false;
            }
            let v = dot(row);
            let w0 = q[0] as u64 + q[1] as u64 * p[MU] as u64 + q[2] as u64 * p[2 * MU] as u64;
            let w1 = q[3] as u64 * p[3 * MU] as u64
                + q[4] as u64 * p[4 * MU] as u64
                + q[5] as u64 * p[5 * MU] as u64;
            let u = fold(w0 as u128 + w1 as u128);
            a += (v as u64 * y as u64) as u128;
            b += (u as u64 * y as u64) as u128;
        }
        if fold(a) != eval(g1) || fold(b) != eval(g2) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    #[test]
    fn nested_roots_and_paired_rows_are_exact() {
        let root = F(F::GEN, 0).pow((P as u64 - 1) >> 17);
        let mut expected = F::ONE;
        for i in 0..(1 << 17) {
            assert_eq!(power17(i), expected.0);
            expected = expected * root;
        }
        fn check<const B: usize, const W: usize>() {
            let a = [fast::constant_for_test(P - 1); W];
            let b = [fast::constant_for_test(1); W];
            let both = [&a, &b];
            assert_eq!(fast::rows(&[P - 1; B], &both), [B as u32, P - B as u32]);
            let row: [u32; B] = std::array::from_fn(|i| (i as u32).wrapping_mul(0x9e37_79b9) % P);
            let mut weights = [a, b];
            for x in [0, 1, 2, P - 1, power17(109), power17(8191)] {
                let mut expected = [0; 2];
                for lane in 0..2 {
                    let base = if lane == 0 { x } else { mul(x, x) };
                    let mut powers = vec![0; 8 * W];
                    let end = fast::prepare_pair(&mut powers, base, &mut weights[lane]);
                    let mut value = 1;
                    for word in powers {
                        assert_eq!(word, value);
                        value = mul(value, base);
                    }
                    assert_eq!(end, value);
                    expected[lane] = row
                        .iter()
                        .rev()
                        .fold(0u32, |acc, &z| (mul(acc, base) + z) % P);
                }
                assert_eq!(fast::rows(&row, &[&weights[0], &weights[1]]), expected);
            }
        }
        check::<227, 29>();
        check::<272, 34>();
        check::<360, 45>();
    }

    // Establish the identities with independent Horner evaluations for
    // f_i = a_i X^1023. Exercise the highest coefficient of each response.
    #[test]
    fn batched_columns_at_both_degrees() {
        for (r, n) in [
            (227usize, 16384usize),
            (241, 16384),
            (270, 16384),
            (272, 16384),
            (331, 32768),
            (360, 32768),
        ] {
            let mut state = 271828u64;
            let mut draw = || {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                ((state >> 32) as u32) % P
            };
            let z: Vec<u32> = (0..ROWS * r).map(|_| draw()).collect();
            let l: Vec<u32> = (0..ROWS * 6).map(|_| draw()).collect();
            let a: Vec<u32> = (0..ROWS).map(|_| draw()).collect();
            let response = |m: &[u32], k: usize, i: usize| {
                a.iter()
                    .zip(m.chunks_exact(k))
                    .fold(F::ZERO, |s, (&b, q)| s + F(b, 0) * F(q[i], 0))
                    .0
            };
            let mut g1 = vec![0; K + r - 1];
            let mut g2 = vec![0; K + 5 * MU];
            for i in 0..r {
                g1[K - 1 + i] = response(&z, r, i);
            }
            for i in 0..6 {
                g2[K - 1 + i * MU] = response(&l, 6, i);
            }
            let ids = [0, 17, n - 1, 17, 1672, 3];
            let w = F(F::GEN, 0).pow((P as u64 - 1) / n as u64);
            let rows: Vec<Vec<u8>> = ids
                .iter()
                .map(|&j| {
                    let t = w.pow(((K - 1) * j) as u64);
                    a.iter()
                        .flat_map(|&y| (t * F(y, 0)).0.to_le_bytes())
                        .collect()
                })
                .collect();
            let mut leaves: Vec<_> = rows.iter().map(|p| p.as_slice()).collect();
            for k in 1..=ids.len() {
                let baseline = columns_v3(&ids[..k], &leaves[..k], &z, &g1, &l, &g2, n);
                assert!(baseline);
                assert_eq!(
                    columns(&ids[..k], &leaves[..k], &z, &g1, &l, &g2, n),
                    baseline
                );
            }
            // A repeated column is still checked at its own position.
            let mut bad_repeat = rows[3].clone();
            bad_repeat[..4].copy_from_slice(&P.to_le_bytes());
            let mut malformed = leaves.clone();
            malformed[3] = &bad_repeat;
            assert!(!columns_v3(&ids, &malformed, &z, &g1, &l, &g2, n));
            assert!(!columns(&ids, &malformed, &z, &g1, &l, &g2, n));
            g1[0] = 1;
            assert!(!columns(&ids, &leaves, &z, &g1, &l, &g2, n));
            g1[0] = 0;
            g2[0] = 1;
            assert!(!columns(&ids, &leaves, &z, &g1, &l, &g2, n));
            g2[0] = 0;
            let mut last = rows.last().unwrap().clone();
            last[4 * ROWS - 4..].copy_from_slice(&P.to_le_bytes());
            *leaves.last_mut().unwrap() = &last;
            assert!(!columns(&ids, &leaves, &z, &g1, &l, &g2, n));
        }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    #[test]
    fn block_sum_at_carry_limit() {
        let mut p = vec![0u32; 4096];
        let mut tw = fast::pairs(p.len());
        let x = P - 1;
        let end = fast::prepare(&mut p, x, &mut tw);
        assert_eq!(end, 1);
        for (i, &a) in p.iter().enumerate() {
            assert_eq!(a, if i % 2 == 0 { 1 } else { x });
        }
        let src = vec![P - 1; 4096];
        p.fill(P - 1);
        for q in &mut tw {
            *q = fast::constant_for_test(P - 1);
        }
        for n in (0..=400).chain([4095, 4096]) {
            assert_eq!(fast::dot(&src[..n], &p, &tw), n as u32);
        }
    }
}
