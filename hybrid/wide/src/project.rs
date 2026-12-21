//! Projection for 32 packed columns. One pass over each row supplies
//! both the direct inner product and the inverse Frobenius inner product.
use crate::field::{E, F, P};
use rayon::prelude::*;

// For each quadratic coordinate of the extension, keep all four products
// xx, yy, xy, yx separate to recover both signs at the end. All arrays
// addressable on 64-bit platforms contribute fewer than 2^64 products
// of at most 62 bits to any individual sum.
type Sums = [[u128; 4]; 3];
#[inline]
fn scalar_sums(a: &[F], b: &[E], v: &mut Sums) {
    for (&F(x, y), &E(f, g, h)) in a.iter().zip(b) {
        for (s, F(u, w)) in v.iter_mut().zip([f, g, h]) {
            s[0] += (x as u64 * u as u64) as u128;
            s[1] += (y as u64 * w as u64) as u128;
            s[2] += (x as u64 * w as u64) as u128;
            s[3] += (y as u64 * u as u64) as u128;
        }
    }
}
#[inline]
fn sums(a: &[F], b: &[E]) -> Sums {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if a.len() >= 16 {
        let n = a.len() & !3;
        let mut s = avx::sums(&a[..n], &b[..n]);
        scalar_sums(&a[n..], &b[n..], &mut s);
        return s;
    }
    let mut s = Sums::default();
    scalar_sums(a, b, &mut s);
    s
}

#[inline]
fn finish<const PAIR: bool>(v: Sums) -> (E, E) {
    let mut direct = [F::ZERO; 3];
    let mut conjugate = [F::ZERO; 3];
    for j in 0..3 {
        let [xx, yy, xy, yx] = v[j].map(|v| (v % P as u128) as u32);
        let a = F(xx, xy);
        let b = F((yy as u64 * F::NR as u64 % P as u64) as u32, yx);
        direct[j] = a + b;
        if PAIR {
            conjugate[j] = a - b;
        }
    }
    let [x, y, z] = direct;
    let [u, v, w] = conjugate;
    (
        E(x, y, z),
        if PAIR { E(u, v, w).inv_frob() } else { E::ZERO },
    )
}
pub(crate) fn dotp(a: &[F], b: &[E]) -> E {
    finish::<false>(sums(a, b)).0
}
/// Returns (sum a_i b_i, sum a_i sigma^-1(b_i)). On F, sigma is the
/// prime Frobenius and acts by negating the second coordinate.
pub(crate) fn dotp_pair(a: &[F], b: &[E]) -> (E, E) {
    finish::<true>(sums(a, b))
}
pub(crate) fn combine(p: &[E], packed: &[F], out: &mut [E]) {
    let n = out.len();
    assert_eq!(p.len().checked_mul(n), Some(packed.len()));
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if n % 4 == 0 && n >= 64 && p.len() == 32 {
        return avx::combine(p, packed, out);
    }
    out.par_chunks_mut(512)
        .enumerate()
        .for_each(|(block, dst)| {
            dst.fill(E::ZERO);
            for (j, &w) in p.iter().enumerate() {
                let start = j * n + block * 512;
                for (v, &x) in dst.iter_mut().zip(&packed[start..]) {
                    *v += w * x
                }
            }
        })
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod avx {
    use super::*;
    use std::arch::x86_64::*;
    type V = __m256i;
    const _: () = assert!(size_of::<F>() == 8 && size_of::<E>() == 24 && P < 1 << 31);

    #[inline(always)]
    unsafe fn splat(x: u32) -> V {
        _mm256_set1_epi32(x as i32)
    }
    // Every contribution contains one or two 31-bit products (<p*2^32
    // total). Accumulating it into [0,p*2^32) stays below 2^64. Conditional
    // subtraction on the high word leaves a residue modulo p*2^32.
    #[inline(always)]
    unsafe fn trim(x: V) -> V {
        _mm256_min_epu32(x, _mm256_sub_epi64(x, _mm256_set1_epi64x((P as i64) << 32)))
    }
    #[inline(always)]
    unsafe fn add_product(s: V, a: V, b: V) -> V {
        trim(_mm256_add_epi64(s, _mm256_mul_epu32(a, b)))
    }
    pub(super) fn sums(a: &[F], b: &[E]) -> Sums {
        assert!(a.len() % 4 == 0 && a.len() == b.len());
        // SAFETY: a full group contains one 32-byte array of F and three
        // 32-byte words of E. All input loads are unaligned and bounded.
        unsafe {
            let mut s = [[_mm256_setzero_si256(); 4]; 3];
            for (x, y) in a.chunks_exact(4).zip(b.chunks_exact(4)) {
                let u = _mm256_loadu_si256(x.as_ptr().cast());
                let lanes = [
                    _mm256_permute4x64_epi64::<0x40>(u),
                    _mm256_permute4x64_epi64::<0xa5>(u),
                    _mm256_permute4x64_epi64::<0xfe>(u),
                ];
                for j in 0..3 {
                    let t = _mm256_loadu_si256(y.as_ptr().cast::<V>().add(j));
                    let v = _mm256_srli_epi64::<32>(t);
                    let l = lanes[j];
                    let h = _mm256_srli_epi64::<32>(l);
                    s[j][0] = add_product(s[j][0], l, t);
                    s[j][1] = add_product(s[j][1], h, v);
                    s[j][2] = add_product(s[j][2], l, v);
                    s[j][3] = add_product(s[j][3], h, t);
                }
            }
            // E consists of three interleaved quadratic symbols. Return each
            // lane to its coordinate once per row instead of per block.
            let mut out = Sums::default();
            for (j, part) in s.into_iter().enumerate() {
                for (k, value) in part.into_iter().enumerate() {
                    let v = std::mem::transmute::<V, [u64; 4]>(value);
                    for (i, x) in v.into_iter().enumerate() {
                        out[(4 * j + i) % 3][k] += x as u128
                    }
                }
            }
            out
        }
    }
    fn weights(E(a, b, c): E) -> [[u32; 3]; 3] {
        let mont = |x: u32| (((x as u64) << 32) % P as u64) as u32;
        [a, b, c].map(|F(x, y)| {
            [
                mont(x),
                mont(y),
                mont((F::NR as u64 * y as u64 % P as u64) as u32),
            ]
        })
    }
    #[inline(always)]
    unsafe fn red(x: V) -> V {
        let t = _mm256_mul_epu32(x, splat(2u32.wrapping_sub(P)));
        _mm256_sub_epi64(x, _mm256_mul_epu32(t, splat(P)))
    }
    #[inline(always)]
    unsafe fn plus2(s: V, x: V, a: V, y: V, b: V) -> V {
        trim(_mm256_add_epi64(
            s,
            _mm256_add_epi64(_mm256_mul_epu32(x, a), _mm256_mul_epu32(y, b)),
        ))
    }
    pub(super) fn combine(p: &[E], packed: &[F], out: &mut [E]) {
        let n = out.len();
        let m: [[[u32; 3]; 3]; 32] = std::array::from_fn(|j| weights(p[j]));
        assert!(n % 4 == 0 && n.checked_mul(m.len()) == Some(packed.len()));
        out.par_chunks_mut(512)
            .enumerate()
            .for_each(|(block, chunk)| {
                // SAFETY: each input column spans n F symbols, n and 512 are
                // multiples of four. Exactly three stores fill four E elements.
                unsafe {
                    for (i, dst) in chunk.chunks_exact_mut(4).enumerate() {
                        let offset = block * 512 + i * 4;
                        let mut s = [[_mm256_setzero_si256(); 2]; 3];
                        for (j, row) in m.iter().enumerate() {
                            let t = _mm256_loadu_si256(packed.as_ptr().add(j * n + offset).cast());
                            let y = _mm256_srli_epi64::<32>(t);
                            for l in 0..3 {
                                let [a, b, nb] = row[l].map(|u| splat(u));
                                s[l][0] = plus2(s[l][0], t, a, y, nb);
                                s[l][1] = plus2(s[l][1], y, a, t, b);
                            }
                        }
                        // Montgomery inputs now need a single reduction per
                        // output coordinate. Quotients are strictly inside (-p,p).
                        let [a, b, c] = s.map(|[x, y]| {
                            let z =
                                _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(x)), red(y));
                            _mm256_min_epu32(z, _mm256_add_epi32(z, splat(P)))
                        });
                        let ab = _mm256_unpacklo_epi64(a, b);
                        let ca = _mm256_unpacklo_epi64(c, _mm256_srli_si256::<8>(a));
                        let bc = _mm256_unpackhi_epi64(b, c);
                        let p = dst.as_mut_ptr().cast::<V>();
                        _mm256_storeu_si256(p, _mm256_permute2x128_si256::<0x20>(ab, ca));
                        _mm256_storeu_si256(p.add(1), _mm256_permute2x128_si256::<0x30>(bc, ab));
                        _mm256_storeu_si256(p.add(2), _mm256_permute2x128_si256::<0x31>(ca, bc));
                    }
                }
            });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn projection_matches_scalar() {
        let mut seed = 12345u64;
        let mut limb = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed as u32) % P
        };
        let mut f = || F(limb(), limb());
        let hi = F(P - 1, P - 1);
        for (n, rows, boundary) in [
            (0, 0, false),
            (2, 1, false),
            (29, 16, false),
            (64, 16, false),
            (512, 16, true),
            (532, 16, false),
            (16384, 32, false),
            (16384, 32, true),
        ] {
            let a: Vec<_> = (0..n * rows)
                .map(|_| if boundary { hi } else { f() })
                .collect();
            let mut extension = || {
                if boundary {
                    E(hi, hi, hi)
                } else {
                    E(f(), f(), f())
                }
            };
            let b: Vec<_> = (0..n).map(|_| extension()).collect();
            let p: Vec<_> = (0..rows).map(|_| extension()).collect();
            let mut out = vec![E::ONE; n];
            combine(&p, &a, &mut out);
            let mut expected = vec![E::ZERO; n];
            for (i, &c) in p.iter().enumerate() {
                let row = &a[i * n..(i + 1) * n];
                if i < 2 {
                    let mut s = E::ZERO;
                    let mut t = E::ZERO;
                    for (&x, &y) in row.iter().zip(&b) {
                        s += y * x;
                        t += y.inv_frob() * x
                    }
                    assert_eq!(dotp(row, &b), s);
                    assert_eq!(dotp_pair(row, &b), (s, t));
                }
                for (x, &v) in expected.iter_mut().zip(row) {
                    *x += c * v;
                }
            }
            assert_eq!(out, expected)
        }
    }
}
