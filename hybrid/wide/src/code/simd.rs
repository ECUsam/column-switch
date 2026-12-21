//! Each AVX2 word holds four canonical quadratic symbols. Coefficients
//! are in Montgomery form so the inputs and outputs stay canonical.
use super::{Symbol, Tap, Weight, E, F, P};
use crate::fold::simd as fs;
use std::arch::x86_64::*;

const _: () = assert!(size_of::<F>() == 8 && size_of::<E>() == 24);
#[inline(always)]
unsafe fn splat(v: u32) -> __m256i {
    _mm256_set1_epi32(v as i32)
}
#[inline(always)]
unsafe fn add(a: __m256i, b: __m256i) -> __m256i {
    let s = _mm256_add_epi32(a, b);
    _mm256_min_epu32(s, _mm256_sub_epi32(s, splat(P)))
}
#[inline(always)]
unsafe fn sub(a: __m256i, b: __m256i) -> __m256i {
    let s = _mm256_sub_epi32(a, b);
    _mm256_min_epu32(s, _mm256_add_epi32(s, splat(P)))
}
#[inline(always)]
unsafe fn red(x: __m256i) -> __m256i {
    let m = _mm256_mul_epu32(x, splat(2u32.wrapping_sub(P)));
    _mm256_sub_epi64(x, _mm256_mul_epu32(m, splat(P)))
}
#[inline(always)]
unsafe fn scale<const PRIME: bool>(v: __m256i, t: Weight) -> __m256i {
    let a = splat(t.a);
    let y = _mm256_srli_epi64::<32>(v);
    let mut re = _mm256_mul_epu32(v, a);
    let mut im = _mm256_mul_epu32(y, a);
    if !PRIME {
        re = _mm256_add_epi64(re, _mm256_mul_epu32(y, splat(t.nb)));
        im = _mm256_add_epi64(im, _mm256_mul_epu32(v, splat(t.b)));
    }
    // Both products summed are <2*p^2 < 2^32*p. Hence each signed
    // quotient after red lies in (-p,p), needing just one correction.
    let u = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(re)), red(im));
    _mm256_min_epu32(u, _mm256_add_epi32(u, splat(P)))
}
#[inline(always)]
pub(super) fn gate<T: Symbol, const R: usize, const FFT: bool>(
    x: &mut [T; R],
    y: &mut [T; R],
    s: Weight,
) {
    op::<T, R, FFT, FFT>(x, y, s)
}
#[inline(always)]
pub(super) fn op<T: Symbol, const R: usize, const FFT: bool, const PRIME: bool>(
    x: &mut [T; R],
    y: &mut [T; R],
    s: Weight,
) {
    assert_eq!(size_of::<[T; R]>() % 32, 0);
    // SAFETY: this private trait has only the repr(C) symbols F and E.
    // Their arrays have no padding, the two slices are disjoint and each
    // unaligned transaction fits one of the 32-byte chunks.
    unsafe {
        for i in 0..size_of::<[T; R]>() / 32 {
            let a = x.as_mut_ptr().cast::<__m256i>().add(i);
            let b = y.as_mut_ptr().cast::<__m256i>().add(i);
            let u = _mm256_loadu_si256(a);
            let v = _mm256_loadu_si256(b);
            let t = scale::<PRIME>(v, s);
            let z = add(u, t);
            let w = if FFT { sub(u, t) } else { add(z, v) };
            _mm256_storeu_si256(a, z);
            _mm256_storeu_si256(b, w);
        }
    }
}
// R=2^32. Every partial sum is in [0,pR). A tap contributes two
// products of canonical limbs, at most 2(p-1)^2 < pR. Thus both
// addition and reduction fit in u64, since 2pR < 2^64.
// Subtracting p from the high word preserves the low word exactly.
// This leaves the sum in Montgomery form until the row is complete.
#[inline(always)]
unsafe fn accumulate(sum: __m256i, x: __m256i, y: __m256i) -> __m256i {
    let bound = _mm256_set1_epi64x((P as i64) << 32);
    let v = _mm256_add_epi64(sum, _mm256_add_epi64(x, y));
    _mm256_min_epu32(v, _mm256_sub_epi32(v, bound))
}

// Three words per pass use six 64-bit lane accumulators. Handling
// all six words at once spills registers on AVX2.
#[inline(always)]
unsafe fn mix_half<const OFFSET: usize>(src: &[[E; 8]], taps: &[Tap]) -> [__m256i; 3] {
    const {
        assert!(OFFSET == 0 || OFFSET == 3);
    }
    let mut re = [_mm256_setzero_si256(); 3];
    let mut im = [_mm256_setzero_si256(); 3];
    for (pos, tap) in taps.iter().enumerate() {
        // The first pass consumes the low half immediately; the second
        // pass revisits the same random rows for the high half. Request
        // both halves three taps ahead. A 192-byte row can span four
        // lines when the allocator has not aligned it to 64 bytes.
        if OFFSET == 0 {
            if let Some(next) = taps.get(pos + 3) {
                // Slice indexing validates the next row. The last prefetch
                // points at its final byte, never one past the allocation.
                let p = src[next.index as usize].as_ptr().cast::<i8>();
                _mm_prefetch::<_MM_HINT_T0>(p);
                _mm_prefetch::<_MM_HINT_T0>(p.add(64));
                _mm_prefetch::<_MM_HINT_T0>(p.add(128));
                _mm_prefetch::<_MM_HINT_T0>(p.add(size_of::<[E; 8]>() - 1));
            }
        }
        let ptr = src[tap.index as usize].as_ptr().cast::<__m256i>();
        let a = splat(tap.c.a);
        let b = splat(tap.c.b);
        let nb = splat(tap.c.nb);
        for i in 0..3 {
            let x = _mm256_loadu_si256(ptr.add(OFFSET + i));
            let y = _mm256_srli_epi64::<32>(x);
            re[i] = accumulate(re[i], _mm256_mul_epu32(x, a), _mm256_mul_epu32(y, nb));
            im[i] = accumulate(im[i], _mm256_mul_epu32(y, a), _mm256_mul_epu32(x, b));
        }
    }
    std::array::from_fn(|i| {
        let u = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(re[i])), red(im[i]));
        _mm256_min_epu32(u, _mm256_add_epi32(u, splat(P)))
    })
}

#[inline(always)]
pub(super) fn mix_row(src: &[[E; 8]], taps: &[Tap]) -> [E; 8] {
    // SAFETY: after source indexing, each half loads three contiguous
    // unaligned words inside a 192-byte array of canonical repr(C) limbs.
    unsafe {
        let result = [mix_half::<0>(src, taps), mix_half::<3>(src, taps)];
        std::mem::transmute::<[[__m256i; 3]; 2], [E; 8]>(result)
    }
}

#[cfg(test)]
#[inline(always)]
fn mix_row_reference(src: &[[E; 8]], taps: &[Tap]) -> [E; 8] {
    // SAFETY: 8 repr(C) elements occupy exactly six unaligned words.
    // All loaded source indices have been bounds checked by slice access.
    unsafe {
        let mut sums = [_mm256_setzero_si256(); 6];
        for tap in taps {
            let ptr = src[tap.index as usize].as_ptr().cast::<__m256i>();
            for (i, a) in sums.iter_mut().enumerate() {
                *a = add(*a, scale::<false>(_mm256_loadu_si256(ptr.add(i)), tap.c));
            }
        }
        std::mem::transmute::<[__m256i; 6], [E; 8]>(sums)
    }
}

#[cfg(test)]
#[test]
fn deferred_mix_matches_scalar_and_immediate_montgomery() {
    let mut state = 0x44df_911f_6327_281au64;
    let mut limb = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % P as u64) as u32
    };
    let top = F(P - 1, P - 1);
    let mut src = vec![[E::ZERO; 8]; 257];
    src[1] = [E(top, top, top); 8];
    for row in &mut src[2..] {
        for x in row {
            *x = E(F(limb(), limb()), F(limb(), limb()), F(limb(), limb()));
        }
    }
    let r = F::from_u32(((1u64 << 32) % P as u64) as u32);
    let negative_inverse = (r.pow((P - 2) as u64) * F(P - 1, 0)).0;
    let max_weight = Weight::new(F(negative_inverse, negative_inverse));
    assert_eq!((max_weight.a, max_weight.b), (P - 1, P - 1));
    let mut taps = vec![
        Tap {
            index: 1,
            c: max_weight
        };
        512
    ];
    for phase in 0..4 {
        if phase != 0 {
            for tap in &mut taps {
                tap.index = if phase == 1 { 1 } else { limb() % 257 };
                tap.c = if phase == 2 {
                    max_weight
                } else {
                    Weight::new(F(limb(), limb()))
                };
            }
        }
        for n in [0, 1, 2, 3, 4, 8, 13, 17, 26, 30, 38, 48, 65, 128, 512] {
            let ts = &taps[..n];
            let mut scalar = [E::ZERO; 8];
            for tap in ts {
                for (dst, &x) in scalar.iter_mut().zip(&src[tap.index as usize]) {
                    *dst += x * tap.c.get();
                }
            }
            let got = mix_row(&src, ts);
            assert_eq!(got, scalar);
            assert_eq!(got, mix_row_reference(&src, ts));
        }
    }
}

// Both operations work on whole 32-byte chunks of the private repr(C) symbols.
#[inline(always)]
pub(super) fn diagonal<T: Symbol, const R: usize>(a: &mut [T; R], c: Weight) {
    const {
        assert!(size_of::<[T; R]>() % 32 == 0);
    }
    // SAFETY: every load and store is contained in a.
    unsafe {
        for i in 0..size_of::<[T; R]>() / 32 {
            let p = a.as_mut_ptr().cast::<__m256i>().add(i);
            _mm256_storeu_si256(p, scale::<false>(_mm256_loadu_si256(p), c));
        }
    }
}
#[inline(always)]
pub(super) fn additive<T: Symbol, const R: usize>(a: &mut [[T; R]], b: &mut [[T; R]]) {
    const {
        assert!(size_of::<[T; R]>() % 32 == 0);
    }
    assert_eq!(a.len(), b.len());
    // SAFETY: disjoint slices of the same length, covered in complete chunks.
    unsafe {
        for i in 0..size_of_val(a) / 32 {
            let p = a.as_mut_ptr().cast::<__m256i>().add(i);
            let q = b.as_mut_ptr().cast::<__m256i>().add(i);
            let y = _mm256_loadu_si256(q);
            let z = add(_mm256_loadu_si256(p), y);
            _mm256_storeu_si256(p, z);
            _mm256_storeu_si256(q, add(z, y));
        }
    }
}

// Carry three tensor indices in registers across the three additions layers.
// Each strip is a disjoint chunk of canonical extension-field elements.
#[inline]
pub(super) fn octet<T: Symbol, const R: usize>(spans: [&mut [[T; R]]; 8]) {
    const {
        assert!(size_of::<[T; R]>() % 32 == 0);
    }
    let len = spans[0].len();
    assert!(spans.iter().all(|s| s.len() == len));
    let ptrs = spans.map(|s| s.as_mut_ptr().cast::<__m256i>());
    // SAFETY: the references are disjoint, all have len entries, and len
    // times the array size is a multiple of a whole vector.
    unsafe {
        for i in 0..len * (size_of::<[T; R]>() / 32) {
            let mut t = ptrs.map(|p| _mm256_loadu_si256(p.add(i)));
            macro_rules! gate {
                ($a:literal, $b:literal) => {{
                    t[$a] = add(t[$a], t[$b]);
                    t[$b] = add(t[$a], t[$b]);
                }};
            }
            gate!(0, 1);
            gate!(2, 3);
            gate!(4, 5);
            gate!(6, 7);
            gate!(0, 2);
            gate!(1, 3);
            gate!(4, 6);
            gate!(5, 7);
            gate!(0, 4);
            gate!(1, 5);
            gate!(2, 6);
            gate!(3, 7);
            for j in 0..8 {
                _mm256_storeu_si256(ptrs[j].add(i), t[j]);
            }
        }
    }
}

// The sparse verifier requests just one half at this node.
#[inline(always)]
pub(super) fn only_child(l: &mut [E], r: &[E], high: bool) {
    assert!(l.len() == r.len() && l.len() % 4 == 0);
    // SAFETY: both slices are disjoint and a group of four E is 96 bytes.
    unsafe {
        for j in 0..size_of_val(l) / 32 {
            let ptr = l.as_mut_ptr().cast::<__m256i>().add(j);
            let b = _mm256_loadu_si256(r.as_ptr().cast::<__m256i>().add(j));
            let sum = add(_mm256_loadu_si256(ptr), b);
            _mm256_storeu_si256(ptr, if high { add(sum, b) } else { sum });
        }
    }
}

/// out[i] = sum over the taps (j, c) of c * roots[(j * i) mod m] for
/// i < out.len(), a multiple of four: the combined generator row of one
/// mixed column when b = k (no slopes). The tap weights are fixed
/// multipliers in Montgomery form, the roots stay canonical, and the
/// deferred accumulation is that of fold/simd.rs, so each output is
/// canonical after one reduction.
pub(crate) fn combine(roots: &[F], taps: &[(usize, F)], out: &mut [F]) {
    assert!(roots.len().is_power_of_two() && out.len() % 4 == 0);
    let mask = roots.len() - 1;
    let weights: Vec<fs::Mont> = taps.iter().map(|&(_, c)| fs::Mont::new(c)).collect();
    // SAFETY: AVX2 is enabled for this target; every index is masked into
    // roots, whose elements are 8-byte #[repr(C)] pairs read as one lane.
    unsafe {
        let base = roots.as_ptr().cast::<i64>();
        for (b, chunk) in out.chunks_exact_mut(4).enumerate() {
            let i0 = 4 * b;
            let z = _mm256_setzero_si256();
            let (mut re, mut im) = (z, z);
            for (&(j, _), &w) in taps.iter().zip(&weights) {
                let x = _mm256_setr_epi64x(
                    *base.add((j * i0) & mask),
                    *base.add((j * (i0 + 1)) & mask),
                    *base.add((j * (i0 + 2)) & mask),
                    *base.add((j * (i0 + 3)) & mask),
                );
                fs::fma(x, w, &mut re, &mut im);
            }
            for (slot, v) in chunk.iter_mut().zip(fs::lanes(fs::finish(re, im))) {
                *slot = F(v as u32, (v >> 32) as u32);
            }
        }
    }
}
