//! A variable-length Reed--Solomon head over F_(p^2). Both limbs share the
//! same base-field twiddles. All rows encode monomial coefficients.
use crate::field::{E, F, P};
use rayon::prelude::*;

const K: usize = 1 << 14;
#[cfg(test)]
const N: usize = 8 * K;
const R: usize = 32;
type Col = [F; R];
const BLOCK: usize = 128;
const TILE: usize = 128;

#[inline]
fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P as u64) as u32
}

#[derive(Clone, Copy)]
struct Tw {
    w: u32,
    #[cfg_attr(
        not(all(target_arch = "x86_64", target_feature = "avx2")),
        allow(dead_code)
    )]
    shoup: u32,
}
impl Tw {
    fn new(w: u32) -> Self {
        Self {
            w,
            shoup: (((w as u64) << 32) / P as u64) as u32,
        }
    }
}

#[cfg(any(test, not(all(target_arch = "x86_64", target_feature = "avx2"))))]
fn portable(a: &mut [Col], b: &mut [Col], tw: &[Tw]) {
    for ((l, r), t) in a.iter_mut().zip(b).zip(tw) {
        for j in 0..R {
            let u = l[j];
            let v = F(mul(r[j].0, t.w), mul(r[j].1, t.w));
            l[j] = u + v;
            r[j] = u - v;
        }
    }
}

// For 0 <= y < p, q=floor(y*floor(w*2^32/p)/2^32) misses floor(yw/p)
// by at most one. The remainder fits in a single word since 2p < 2^32.
// Even and odd products supply alternating high words for the quotient.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
fn butterfly(a: &mut [Col], b: &mut [Col], tw: &[Tw]) {
    use std::arch::x86_64::*;
    const {
        assert!(std::mem::size_of::<Col>() == 256 && P < 1 << 31);
    }
    // SAFETY: F is repr(C) over two u32 residues. Each of the eight
    // unaligned vectors lies inside one 256-byte column; slices are disjoint.
    unsafe {
        let p = _mm256_set1_epi32(P as i32);
        for ((l, r), t) in a.iter_mut().zip(b).zip(tw) {
            let w = _mm256_set1_epi32(t.w as i32);
            let s = _mm256_set1_epi32(t.shoup as i32);
            let pl = l.as_mut_ptr().cast::<__m256i>();
            let pr = r.as_mut_ptr().cast::<__m256i>();
            for j in 0..8 {
                let x = _mm256_loadu_si256(pl.add(j));
                let y = _mm256_loadu_si256(pr.add(j));
                let ev = _mm256_mul_epu32(y, s);
                let od = _mm256_mul_epu32(_mm256_srli_epi64::<32>(y), s);
                let q = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(ev), od);
                let z = _mm256_sub_epi32(_mm256_mullo_epi32(y, w), _mm256_mullo_epi32(q, p));
                let v = _mm256_min_epu32(z, _mm256_sub_epi32(z, p));
                let sum = _mm256_add_epi32(x, v);
                let diff = _mm256_sub_epi32(x, v);
                _mm256_storeu_si256(pl.add(j), _mm256_min_epu32(sum, _mm256_sub_epi32(sum, p)));
                _mm256_storeu_si256(pr.add(j), _mm256_min_epu32(diff, _mm256_add_epi32(diff, p)));
            }
        }
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
fn butterfly(a: &mut [Col], b: &mut [Col], tw: &[Tw]) {
    portable(a, b, tw)
}

pub struct Rs {
    roots: Vec<Tw>,
    n: usize,
}
impl Rs {
    pub fn verifier(n: usize) -> Self {
        Self {
            roots: Vec::new(),
            n,
        }
    }
    pub fn new(n: usize) -> Self {
        if n == 6 * K {
            let mut a = Self::new(8 * K);
            a.n = n;
            return a;
        }
        assert!(n.is_power_of_two() && (4 * K..=32 * K).contains(&n));
        let omega = F::from_u32(F::GEN).pow((P as u64 - 1) / n as u64);
        assert_eq!(omega.pow((n / 2) as u64), F(P - 1, 0));
        let mut roots = vec![Tw::new(1); n];
        // Each stage [m,2m) uses the first m powers of an order-2m root.
        let mut m = n / 2;
        let mut step = omega.0;
        while m >= 2 {
            let mut y = 1;
            for t in &mut roots[m..2 * m] {
                *t = Tw::new(y);
                y = mul(y, step);
            }
            step = mul(step, step);
            m /= 2;
        }
        Self { roots, n }
    }

    pub fn pp_bytes(&self) -> usize {
        self.roots.len() * std::mem::size_of::<Tw>()
    }

    pub(crate) fn root(&self, i: usize) -> u32 {
        assert!(i < self.n);
        if self.n == 6 * K {
            let idx = (i / (2 * K)) + 4 * (i % (2 * K));
            return self.omega8(idx);
        }
        if self.roots.is_empty() {
            return F::from_u32(F::GEN)
                .pow((P as u64 - 1) / self.n as u64 * i as u64)
                .0;
        }
        let r = self.roots[self.n / 2 + (i % (self.n / 2))].w;
        if i >= self.n / 2 {
            P - r
        } else {
            r
        }
    }

    // Three cosets of order 2*K. The prime only needs an 8*K root.
    fn omega8(&self, i: usize) -> u32 {
        if self.roots.is_empty() {
            return F::from_u32(F::GEN)
                .pow((P as u64 - 1) / (8 * K) as u64 * i as u64)
                .0;
        }
        let y = self.roots[4 * K + i % (4 * K)].w;
        if i >= 4 * K {
            P - y
        } else {
            y
        }
    }
    pub fn head(&self, input: &[F]) -> Vec<Col> {
        self.part(input, K, 0)
    }
    pub(crate) fn part(&self, input: &[F], size: usize, offset: usize) -> Vec<Col> {
        let (mut out, stride) = self.prefix(input, size, offset);
        Self::tiles(&mut out, stride, TILE)
            .into_par_iter()
            .for_each(|(off, mut tile)| self.high(stride, off, &mut tile));
        out
    }

    /// Eight strips per job. The same layout applies to the digest output.
    fn tiles<T>(values: &mut [T], stride: usize, width: usize) -> Vec<(usize, [&mut [T]; 8])> {
        assert_eq!(stride % width, 0);
        assert_eq!(values.len() % (8 * stride), 0);
        let mut jobs = Vec::with_capacity(values.len() / (8 * width));
        for part in values.chunks_exact_mut(8 * stride) {
            let mut strips = part.chunks_exact_mut(stride);
            let mut it: [_; 8] =
                std::array::from_fn(|_| strips.next().unwrap().chunks_exact_mut(width));
            for off in (0..stride).step_by(width) {
                let tile: [_; 8] = std::array::from_fn(|j| it[j].next().unwrap());
                jobs.push((off, tile));
            }
        }
        jobs
    }

    fn high(&self, stride: usize, off: usize, tile: &mut [&mut [Col]; 8]) {
        for width in [1, 2, 4] {
            for group in tile.chunks_exact_mut(2 * width) {
                let (a, b) = group.split_at_mut(width);
                for j in 0..width {
                    let base = (width + j) * stride + off;
                    butterfly(a[j], b[j], &self.roots[base..base + TILE]);
                }
            }
        }
    }
    #[cfg(all(
        not(feature = "unfused"),
        target_arch = "x86_64",
        target_feature = "sha",
        target_feature = "ssse3"
    ))]
    pub(crate) fn length(&self) -> usize {
        self.n
    }

    // Emit complete height-three subtrees while the last FFT strips are hot.
    #[cfg(all(
        not(feature = "unfused"),
        target_arch = "x86_64",
        target_feature = "sha",
        target_feature = "ssse3"
    ))]
    pub(crate) fn head_with_subtrees(
        &self,
        input: &[F],
        bottom: &mut [crate::merkle::Hash],
        emit: impl Fn(usize, &[Col], &mut [crate::merkle::Hash]) + Sync,
    ) -> Vec<Col> {
        const GROUP: usize = 8;
        assert_eq!(bottom.len(), self.n / GROUP);
        let (mut out, stride) = self.prefix(input, K, 0);
        let chunks = Self::tiles(&mut out, stride, TILE);
        let roots = Self::tiles(bottom, stride / GROUP, TILE / GROUP);
        let jobs_per_coset = stride / TILE;
        chunks.into_par_iter().zip_eq(roots).enumerate().for_each(
            |(job, ((off, mut tile), (root_off, dst)))| {
                debug_assert_eq!(off, root_off * GROUP);
                let base = (job / jobs_per_coset) * (8 * stride) + off;
                self.high(stride, off, &mut tile);
                for (lane, (cols, hashes)) in tile.into_iter().zip(dst).enumerate() {
                    emit(base + lane * stride, cols, hashes);
                }
            },
        );
        out
    }

    fn prefix(&self, input: &[F], size: usize, offset: usize) -> (Vec<Col>, usize) {
        assert_eq!(input.len(), R * K);
        assert!((size == K || size == K / 2) && offset + size <= K);
        let mut out = Vec::<Col>::with_capacity(self.n);
        // Split the domain into 64 tiles. Each tile uses size/64 raw columns.
        let six = self.n == 6 * K;
        let span = if six { 2 * K } else { self.n };
        let factor = span / size;
        let first = span / 64;
        assert_eq!(first * 64, span);
        if six {
            assert_eq!(size, K);
        }
        out.spare_capacity_mut()[..self.n]
            .par_chunks_mut(first)
            .enumerate()
            .for_each(|(i, block)| {
                for (j, dst) in block.chunks_exact_mut(factor).enumerate() {
                    let k = ((i % 64) * (first / factor) + j).reverse_bits()
                        >> (usize::BITS - size.ilog2());
                    let col = if six && i >= 64 {
                        let t = self.omega8((i / 64) * k);
                        std::array::from_fn(|l| {
                            let v = input[l * K + offset + k];
                            F(mul(v.0, t), mul(v.1, t))
                        })
                    } else {
                        std::array::from_fn(|l| input[l * K + offset + k])
                    };
                    dst.fill(std::mem::MaybeUninit::new(col));
                }
                // SAFETY: first is a multiple of factor. Every slot in the chunk
                // was initialized above, and no other thread has access to it.
                let block = unsafe {
                    std::slice::from_raw_parts_mut(block.as_mut_ptr().cast::<Col>(), first)
                };
                let mut m = factor;
                while m < first {
                    for part in block.chunks_exact_mut(2 * m) {
                        let (a, b) = part.split_at_mut(m);
                        butterfly(a, b, &self.roots[m..2 * m]);
                    }
                    m *= 2;
                }
            });
        // SAFETY: all self.n slots are now initialized in the joined tasks.
        unsafe { out.set_len(self.n) };
        // The last six stages are two passes over eight strips each.
        Self::tiles(&mut out, first, TILE)
            .into_par_iter()
            .for_each(|(off, mut tile)| self.high(first, off, &mut tile));
        (out, 8 * first)
    }

    /// Sum of eta_j times the evaluations of the queried columns, four
    /// columns per register where AVX2 is available.
    pub fn eval_batch(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(ids.len(), eta.len());
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            assert_eq!(point.len(), K.ilog2() as usize);
            // A lean verifier has no O(n) twiddle cache. Recover its roots
            // with two base-field products using the same fixed 2^17-th
            // root as the tail. Preserve the nonconsecutive 6x cosets.
            let xs: Vec<u32> = if !cfg!(feature = "legacy-field")
                && self.roots.is_empty()
                && (self.n == 6 * K || self.n == 8 * K)
            {
                ids.iter()
                    .map(|&j| {
                        assert!(j < self.n);
                        let index = if self.n == 6 * K {
                            j / (2 * K) + 4 * (j % (2 * K))
                        } else {
                            j
                        };
                        crate::fastcheck::power17(index)
                    })
                    .collect()
            } else {
                ids.iter().map(|&j| self.root(j)).collect()
            };
            let ys = crate::code::eval_avx::geometric_eval_avx(&xs, point);
            return eta.iter().zip(ys).fold(E::ZERO, |acc, (&e, y)| acc + e * y);
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        ids.iter()
            .zip(eta)
            .fold(E::ZERO, |acc, (&j, &e)| acc + e * self.eval(j, point))
    }
    #[cfg_attr(all(target_arch = "x86_64", target_feature = "avx2"), allow(dead_code))]
    pub fn eval(&self, index: usize, point: &[E]) -> E {
        assert_eq!(point.len(), K.ilog2() as usize);
        let mut x = self.root(index);
        let mut y = E::ONE;
        for &u in point.iter().rev() {
            y = y * (E::ONE - u + u * F(x, 0));
            x = mul(x, x);
        }
        y
    }

    // D_I^T eta. Split each exponent into a multiple of BLOCK and an
    // offset in the block. Every lane now shares the short powers table.
    pub fn add_rows(&self, w: &mut [E], indices: &[usize], eta: &[E]) {
        assert_eq!(w.len(), K);
        assert_eq!(indices.len(), eta.len());
        assert!(eta.len() <= K);
        if eta.is_empty() {
            return;
        }
        self.add_part(w, indices, eta);
    }
    pub(crate) fn add_part(&self, w: &mut [E], indices: &[usize], eta: &[E]) {
        assert_eq!(indices.len(), eta.len());
        if indices.is_empty() {
            return;
        }
        assert!(indices.len() <= K && w.len() % BLOCK == 0);
        let mut local = vec![[0u32; 4]; (BLOCK / 4) * indices.len()];
        let mut steps = Vec::with_capacity(indices.len());
        for (j, &idx) in indices.iter().enumerate() {
            let r = self.root(idx);
            let mut x = 1;
            for row in local.chunks_exact_mut(indices.len()) {
                for a in &mut row[j] {
                    *a = x;
                    x = mul(x, r);
                }
            }
            steps.push(F(x, 0));
        }
        w.par_chunks_mut(BLOCK).enumerate().for_each(|(i, block)| {
            let weights: Vec<_> = eta
                .iter()
                .zip(&steps)
                .map(|(&a, &b)| a * b.pow(i as u64))
                .collect();
            for (out, row) in block
                .chunks_exact_mut(4)
                .zip(local.chunks_exact(indices.len()))
            {
                crate::code::adjoint::dot4(out, row, &weights)
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn butterfly_edge_and_random_residues() {
        let mut s = 93u64;
        let mut rnd = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
            (s >> 32) as u32 % P
        };
        let mut make = || -> Vec<Col> {
            (0..128)
                .map(|_| {
                    std::array::from_fn(|j| match j {
                        0 => F(0, P - 1),
                        1 => F(P - 1, P - 1),
                        _ => F(rnd(), rnd()),
                    })
                })
                .collect()
        };
        let mut a = make();
        let mut b = make();
        let tw: Vec<_> = (0..a.len())
            .map(|i| {
                Tw::new(match i {
                    0 => 0,
                    1 => 1,
                    2 => P - 1,
                    _ => rnd(),
                })
            })
            .collect();
        let mut u = a.clone();
        let mut v = b.clone();
        butterfly(&mut a, &mut b, &tw);
        portable(&mut u, &mut v, &tw);
        assert_eq!((a, b), (u, v));
    }
    #[test]
    fn verifier_batch_matches_scalar_on_both_coset_domains() {
        let point: Vec<E> = (0..14)
            .map(|i| E(F(i + 1, P - 1 - i), F(2 * i, 7), F(P - 31, 19 * i)))
            .collect();
        for n in [6 * K, 8 * K] {
            let lean = Rs::verifier(n);
            let full = Rs::new(n);
            let ids = [0, 2 * K - 1, 2 * K, 4 * K - 1, 4 * K, n - 1, n / 2, 0, 7];
            let eta = &point[..ids.len()];
            let want = ids
                .iter()
                .zip(eta)
                .fold(E::ZERO, |a, (&j, &e)| a + e * lean.eval(j, &point));
            assert_eq!(lean.eval_batch(&ids, eta, &point), want);
            assert_eq!(full.eval_batch(&ids, eta, &point), want);
        }
    }
    #[test]
    fn direct_generator_and_batch() {
        let rs = Rs::new(N);
        let base = F::from_u32(F::GEN).pow((P as u64 - 1) / N as u64);
        let input: Vec<_> = (0..K * R)
            .map(|i| {
                let a = (i as u32).wrapping_mul(0xba4033a9) % P;
                F(a, P - 1 - a)
            })
            .collect();
        let code = rs.head(&input);
        let point: Vec<_> = (0..14)
            .map(|i| E(F(i + 1, i), F(i * 11, 5), F(3, i)))
            .collect();
        let indices = [0, 2, 517, 67543, 116444, N / 2, N - 7, N - 1, 2];
        let eta = &point[..indices.len()];
        let mut vec = vec![E::ONE; K];
        rs.add_rows(&mut vec, &indices, eta);
        let mut direct = vec![E::ONE; K];
        for (j, (&row, &a)) in indices.iter().zip(eta).enumerate() {
            let r = base.pow(row as u64);
            let lane = (j * 5) % R;
            let mut power = F::ONE;
            let mut expected = F::ZERO;
            let mut ev = E::ZERO;
            for i in 0..K {
                expected += input[lane * K + i] * power;
                direct[i] += a * power;
                let mut e = E::from(power);
                for (b, &t) in point.iter().rev().enumerate() {
                    e = e * if i >> b & 1 == 0 { E::ONE - t } else { t };
                }
                ev += e;
                power = power * r;
            }
            assert_eq!(code[row][lane], expected);
            assert_eq!(rs.eval(row, &point), ev);
        }
        assert_eq!(vec, direct);
    }
}
