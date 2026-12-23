//! Generator of the mother code is a tensor of [1,c] high factors and
//! a low Vandermonde row. Uniform mix taps are sampled with replacement.
use crate::{
    field::{E, F, P},
    Tape,
};
use rayon::prelude::*;
use std::ops::{Add, Mul, Sub};
#[cfg(test)]
const SHAPES: [(usize, usize, usize, usize); 4] = [
    (32768, 262144, 32, 0),
    (4096, 32768, 4, 38),
    (512, 16384, 4, 30),
    (64, 8192, 4, 26),
];

// Only the multipliers are stored in Montgomery form. Both primes
// satisfy p^{-1}=2-p mod 2^32.
#[derive(Clone, Copy)]
#[repr(C)]
struct Weight {
    a: u32,
    b: u32,
    nb: u32,
}
impl Weight {
    fn new(x: F) -> Self {
        let mont = |v: u32| (((v as u64) << 32) % P as u64) as u32;
        let b = mont(x.1);
        Self {
            a: mont(x.0),
            b,
            nb: ((b as u64 * F::NR as u64) % P as u64) as u32,
        }
    }
    #[inline(always)]
    fn get(self) -> F {
        let unpack = |v: u32| {
            let m = v.wrapping_mul(2u32.wrapping_sub(P));
            let t = ((m as u64 * P as u64) >> 32) as u32;
            if v == 0 {
                0
            } else {
                P - t
            }
        };
        F(unpack(self.a), unpack(self.b))
    }
}
// A quadratic coefficient with Shoup constants for products by base-field
// elements: x r mod p = x r - floor(x r / p) p, the quotient estimated from
// floor(x 2^32 / p) r >> 32, which is off by at most one.
#[derive(Clone, Copy)]
struct Shoup {
    x: [u32; 2],
    s: [u32; 2],
}
impl Shoup {
    fn new(c: F) -> Self {
        let sh = |x: u32| (((x as u64) << 32) / P as u64) as u32;
        Self {
            x: [c.0, c.1],
            s: [sh(c.0), sh(c.1)],
        }
    }
    #[inline(always)]
    fn times(self, r: u32) -> F {
        let one = |i: usize| {
            let q = ((self.s[i] as u64 * r as u64) >> 32) as u32;
            let t = self.x[i].wrapping_mul(r).wrapping_sub(q.wrapping_mul(P));
            if t >= P {
                t - P
            } else {
                t
            }
        };
        F(one(0), one(1))
    }
}
#[derive(Clone, Copy)]
struct Tap {
    index: u32,
    c: Weight,
}
mod base;
mod dense;
mod diagonal;
mod fastdiag;
pub struct Code {
    matrix: Option<base::Matrix>,
    diagonal: Vec<Weight>,
    prime: bool,
    k: usize,
    n: usize,
    b: usize,
    d: usize,
    roots: Vec<F>,
    tw: Vec<Vec<Weight>>,
    slopes: Vec<Vec<Weight>>,
    mix: Vec<Tap>,
    source: Option<Tape>,
}
trait Symbol:
    Copy + Send + Sync + Add<Output = Self> + Sub<Output = Self> + Mul<F, Output = Self>
{
}
impl Symbol for F {}
impl Symbol for E {}
pub(crate) mod adjoint;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub(crate) mod eval_avx;
mod sampled;

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod simd;
#[inline(always)]
fn gate<T: Symbol, const R: usize, const FFT: bool>(x: &mut [T; R], y: &mut [T; R], s: Weight) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    simd::gate::<T, R, FFT>(x, y, s);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        let c = s.get();
        for i in 0..R {
            let t = y[i] * c;
            if FFT {
                y[i] = x[i] - t;
                x[i] = x[i] + t;
            } else {
                x[i] = x[i] + t;
                y[i] = x[i] + y[i];
            }
        }
    }
}
#[inline(always)]
fn mix_row(src: &[[E; 8]], taps: &[Tap]) -> [E; 8] {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        simd::mix_row(src, taps)
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        let mut out = [E::ZERO; 8];
        for t in taps {
            let y = &src[t.index as usize];
            let c = t.c.get();
            for i in 0..8 {
                out[i] += y[i] * c;
            }
        }
        out
    }
}
#[inline(always)]
fn paired<T: Symbol, const R: usize>(x: &mut [T; R], y: &mut [T; R], s: Weight, prime: bool) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if prime {
        simd::op::<_, R, false, true>(x, y, s);
        return;
    }
    let _ = prime;
    gate::<_, R, false>(x, y, s);
}
// Transpose of one radix-2 FFT layer on a flat vector: a += b, b = (a - b) c.
// With a full-length Vandermonde mother (b = k) the whole vector is one
// piece, so the layers are parallelized here instead of across pieces.
fn transposed_layer(v: &mut [E], t: &[Weight], parallel: bool) {
    #[inline(always)]
    fn butterflies(lo: &mut [E], hi: &mut [E], tw: &[Weight]) {
        for ((a, b), &c) in lo.iter_mut().zip(hi).zip(tw) {
            if *a == E::ZERO && *b == E::ZERO {
                continue;
            }
            let diff = *a - *b;
            *a += *b;
            *b = diff * c.get();
        }
    }
    let h = t.len();
    debug_assert!(h.is_power_of_two() && v.len() % (2 * h) == 0);
    if !parallel || v.len() < 8192 {
        for pair in v.chunks_exact_mut(2 * h) {
            let (lo, hi) = pair.split_at_mut(h);
            butterflies(lo, hi, t);
        }
    } else if h >= 1024 {
        v.par_chunks_exact_mut(2 * h).for_each(|pair| {
            let (lo, hi) = pair.split_at_mut(h);
            lo.par_chunks_mut(512)
                .zip(hi.par_chunks_mut(512))
                .zip(t.par_chunks(512))
                .for_each(|((a, b), c)| butterflies(a, b, c));
        });
    } else {
        v.par_chunks_exact_mut(4096).for_each(|group| {
            for pair in group.chunks_exact_mut(2 * h) {
                let (lo, hi) = pair.split_at_mut(h);
                butterflies(lo, hi, t);
            }
        });
    }
}
fn layer<T: Symbol, const R: usize, const FFT: bool>(x: &mut [[T; R]], s: &[Weight]) {
    for pair in x.chunks_exact_mut(2 * s.len()) {
        let (a, b) = pair.split_at_mut(s.len());
        for ((u, v), &c) in a.iter_mut().zip(b).zip(s) {
            gate::<_, R, FFT>(u, v, c);
        }
    }
}
impl Code {
    #[cfg(test)]
    pub fn new(stage: usize, tape: &mut Tape) -> Self {
        Self::build(stage, tape, false)
    }
    #[cfg(test)]
    pub fn build(stage: usize, tape: &mut Tape, lean: bool) -> Self {
        let (_, _, b, d) = SHAPES[stage];
        Self::configured(stage, tape, lean, b, d)
    }
    #[cfg(test)]
    pub(crate) fn configured(
        stage: usize,
        tape: &mut Tape,
        lean: bool,
        b: usize,
        d: usize,
    ) -> Self {
        Self::sized(stage, tape, lean, b, d, SHAPES[stage].1)
    }
    #[cfg(test)]
    pub(crate) fn sized(
        stage: usize,
        tape: &mut Tape,
        lean: bool,
        b: usize,
        d: usize,
        n: usize,
    ) -> Self {
        Self::make(SHAPES[stage].0, tape, lean, b, d, n, false, false)
    }
    #[cfg(test)]
    pub(crate) fn cauchy(
        stage: usize,
        tape: &mut Tape,
        lean: bool,
        b: usize,
        d: usize,
        n: usize,
        prime: bool,
    ) -> Self {
        Self::make(SHAPES[stage].0, tape, lean, b, d, n, true, prime)
    }
    /// A mixed row code on a full-length Vandermonde (Reed-Solomon) mother:
    /// every output row is a uniform combination of d mother rows.
    pub(crate) fn mixed(stage: usize, tape: &mut Tape, lean: bool, n: usize, d: usize) -> Self {
        let k = 16384 >> (stage * 3);
        Self::make(k, tape, lean, k, d, n, false, false)
    }
    pub(crate) fn lift(&mut self) {
        assert_eq!(self.b, 16);
        self.matrix = Some(base::Matrix::lifted(self.roots.len()));
    }
    pub(crate) fn wide(
        stage: usize,
        tape: &mut Tape,
        lean: bool,
        n: usize,
        base: Option<usize>,
    ) -> Self {
        let k = 16384 >> (stage * 3);
        Self::make(
            k,
            tape,
            lean,
            base.unwrap_or(k),
            0,
            n,
            base.is_some(),
            false,
        )
    }
    fn make(
        k: usize,
        tape: &mut Tape,
        lean: bool,
        b: usize,
        d: usize,
        n: usize,
        cauchy: bool,
        prime: bool,
    ) -> Self {
        let base = tape.clone();
        tape.absorb(13, &[]);

        assert!(n.is_power_of_two() && n >= k && n / k <= 1024);
        assert!(cauchy || (P - 1) as usize % n == 0);
        assert!(b.is_power_of_two() && b >= 4 && b <= k);
        let m = b * (n / k);
        let (roots, tw, matrix) = if cauchy {
            (vec![F::ZERO; m], Vec::new(), Some(base::Matrix::new(m, b)))
        } else {
            let omega = F::from_u32(F::GEN).pow(((P - 1) as usize / m) as u64);
            assert_eq!(omega.pow((m / 2) as u64), F(P - 1, 0));
            let roots: Vec<F> = (0..m)
                .scan(F::ONE, |x, _| {
                    let y = *x;
                    *x = *x * omega;
                    Some(y)
                })
                .collect();
            let tw = (0..b.ilog2())
                .map(|i| {
                    let h = (n / k) << i;
                    (0..h)
                        .map(|j| Weight::new(roots[j * (m / (2 * h))]))
                        .collect()
                })
                .collect();
            (roots, tw, None)
        };
        let slopes = (0..(k / b).ilog2())
            .map(|i| {
                (0..(m << i))
                    .map(|_| {
                        Weight::new(if prime {
                            F(tape.limb(), 0)
                        } else {
                            tape.base()
                        })
                    })
                    .collect()
            })
            .collect();
        // Each mixed row is a separate logical stream. Full expansion and
        // verifier-only random access consume identical coins, including rejects.
        let mix = if lean || d == 0 {
            vec![]
        } else {
            let mut a = vec![
                Tap {
                    index: 0,
                    c: Weight::new(F::ZERO)
                };
                n * d
            ];
            a.par_chunks_exact_mut(d).enumerate().for_each(|(j, row)| {
                let mut rng = Self::row_tape(&base, j);
                for tap in row {
                    tap.index = rng.index(n) as u32;
                    tap.c = Weight::new(rng.base());
                }
            });
            a
        };
        Self {
            k,
            n,
            b,
            d,
            matrix,
            diagonal: Vec::new(),
            prime,
            roots,
            tw,
            slopes,
            mix,
            source: (lean && d != 0).then_some(base),
        }
    }
    fn row_tape(source: &Tape, j: usize) -> Tape {
        let mut t = source.clone();
        t.absorb(14, &(j as u32).to_le_bytes());
        t
    }
    pub fn n(&self) -> usize {
        self.n
    }
    /// Mixed rows over a full-length Vandermonde (RS) mother.
    pub(crate) fn full_mother(&self) -> bool {
        self.b == self.k && self.d != 0
    }
    pub fn k(&self) -> usize {
        self.k
    }
    pub fn pp_bytes(&self) -> usize {
        self.diagonal.len() * size_of::<Weight>()
            + self.matrix.as_ref().map_or(0, |m| m.bytes())
            + self.roots.len() * size_of::<F>()
            + self
                .tw
                .iter()
                .chain(&self.slopes)
                .map(|v| v.len() * size_of::<Weight>())
                .sum::<usize>()
            + self.mix.len() * size_of::<Tap>()
    }
    fn mother<T: Symbol, const R: usize>(&self, input: &[T]) -> Vec<[T; R]> {
        assert_eq!(input.len(), R * self.k);
        if !self.diagonal.is_empty() {
            return self.diagonal_encode(input);
        }
        let mut out: Vec<[T; R]> = Vec::with_capacity(self.n);
        // Six final paired levels run in two groups of three. Keep short
        // direct tails split across workers, even with 4096 output rows.
        let block = if self.d != 0 {
            1024
        } else if self.matrix.is_some() {
            (self.n / 64).clamp(512, 4096)
        } else {
            4096
        };
        let m = self.roots.len();
        let f = self.n / self.k;
        let rev: Vec<usize> = (0..self.b)
            .map(|i| i.reverse_bits() >> (usize::BITS - self.b.ilog2()))
            .collect();
        // Full-length Vandermonde control. Fuse replication with the
        // first local stages, then parallelize over disjoint strips.
        if self.b == self.k && self.matrix.is_none() {
            let tile = 1024;
            let cut = (tile / f).ilog2() as usize;
            assert_eq!(m, self.n);
            assert_eq!(tile % f, 0);
            assert_eq!(self.n % tile, 0);
            out.spare_capacity_mut()[..self.n]
                .par_chunks_exact_mut(tile)
                .enumerate()
                .for_each(|(id, piece)| {
                    for (dst, &j) in piece.chunks_exact_mut(f).zip(&rev[id * (tile / f)..]) {
                        let value = std::array::from_fn(|r| input[r * self.k + j]);
                        dst.fill(std::mem::MaybeUninit::new(value));
                    }
                    // SAFETY: tile/f disjoint groups initialized above.
                    let v = unsafe {
                        std::slice::from_raw_parts_mut(piece.as_mut_ptr().cast::<[T; R]>(), tile)
                    };
                    for t in &self.tw[..cut] {
                        layer::<_, R, true>(v, t);
                    }
                });
            // SAFETY: tile divides n, all elements initialized.
            unsafe {
                out.set_len(self.n);
            }
            for t in &self.tw[cut..] {
                out.par_chunks_exact_mut(2 * t.len()).for_each(|piece| {
                    let (a, b) = piece.split_at_mut(t.len());
                    a.par_chunks_mut(256)
                        .zip(b.par_chunks_mut(256))
                        .zip(t.par_chunks(256))
                        .for_each(|((lo, hi), tw)| {
                            for ((u, v), &c) in lo.iter_mut().zip(hi).zip(tw) {
                                gate::<_, R, true>(u, v, c);
                            }
                        });
                });
            }
            return out;
        }
        let block = usize::max(block, m);
        let early = (block / m).ilog2() as usize;
        assert_eq!(self.n % block, 0);
        assert_eq!(block % m, 0);
        assert_eq!(m, rev.len() * f);
        // Fuse zero-padding and the first log2(f) FFT stages into replication.
        out.spare_capacity_mut()[..self.n]
            .par_chunks_exact_mut(block)
            .enumerate()
            .for_each(|(id, piece)| {
                for (j, seed) in piece.chunks_exact_mut(m).enumerate() {
                    if let Some(mat) = &self.matrix {
                        mat.seed(self.b, input, self.k, (id * (block / m) + j) * self.b, seed);
                        continue;
                    }
                    let beg = (id * (block / m) + j) * self.b;
                    for (dst, &i) in seed.chunks_exact_mut(f).zip(&rev) {
                        let value = std::array::from_fn(|r| input[r * self.k + beg + i]);
                        dst.fill(std::mem::MaybeUninit::new(value));
                    }
                }
                // SAFETY: every disjoint group of f elements initialized above.
                let piece = unsafe {
                    std::slice::from_raw_parts_mut(piece.as_mut_ptr().cast::<[T; R]>(), piece.len())
                };
                for t in &self.tw {
                    layer::<_, R, true>(piece, t);
                }
                for s in &self.slopes[..early] {
                    if self.prime {
                        for pair in piece.chunks_exact_mut(2 * s.len()) {
                            let (a, b) = pair.split_at_mut(s.len());
                            for ((u, v), &c) in a.iter_mut().zip(b).zip(s) {
                                paired::<_, R>(u, v, c, true);
                            }
                        }
                    } else {
                        layer::<_, R, false>(piece, s);
                    }
                }
            });
        // SAFETY: all n/block complete chunks initialized.
        unsafe {
            out.set_len(self.n);
        }
        if block * 64 == self.n && self.d == 0 {
            let first = block;
            // Each high pass fuses three radix-2 stages on eight disjoint
            // strips. Tiling gives parallel work even in the final butterfly.
            const TILE: usize = 64;
            assert_eq!(first % TILE, 0);
            for stride in [first, 8 * first] {
                let mut jobs = Vec::with_capacity(self.n / (8 * TILE));
                for part in out.chunks_exact_mut(8 * stride) {
                    let mut strips = part.chunks_exact_mut(stride);
                    let mut it: [_; 8] =
                        std::array::from_fn(|_| strips.next().unwrap().chunks_exact_mut(TILE));
                    for off in (0..stride).step_by(TILE) {
                        let tile: [_; 8] = std::array::from_fn(|j| it[j].next().unwrap());
                        jobs.push((off, tile));
                    }
                }
                jobs.into_par_iter().for_each(|(off, mut tile)| {
                    for width in [1, 2, 4] {
                        for group in tile.chunks_exact_mut(2 * width) {
                            let (a, b) = group.split_at_mut(width);
                            for j in 0..width {
                                let s = &self.slopes[(width * stride / m).ilog2() as usize];
                                let base = j * stride + off;
                                for ((u, v), &c) in a[j]
                                    .iter_mut()
                                    .zip(b[j].iter_mut())
                                    .zip(&s[base..base + TILE])
                                {
                                    paired::<_, R>(u, v, c, self.prime);
                                }
                            }
                        }
                    }
                });
            }

            return out;
        }
        for s in &self.slopes[early..] {
            out.par_chunks_exact_mut(2 * s.len()).for_each(|block| {
                let (a, b) = block.split_at_mut(s.len());
                a.par_chunks_mut(512)
                    .zip(b.par_chunks_mut(512))
                    .zip(s.par_chunks(512))
                    .for_each(|((lo, hi), sl)| {
                        for ((u, v), &c) in lo.iter_mut().zip(hi).zip(sl) {
                            paired::<_, R>(u, v, c, self.prime);
                        }
                    });
            });
        }
        out
    }
    pub fn head(&self, input: &[F]) -> Vec<[F; 32]> {
        assert_eq!(self.d, 0);
        self.mother(input)
    }
    pub fn tail(&self, input: &[E]) -> Vec<[E; 8]> {
        assert!(self.source.is_none());
        let src = self.mother::<_, 8>(input);
        if self.d == 0 {
            return src;
        }
        self.mix
            .par_chunks_exact(self.d)
            .with_min_len(64)
            .map(|t| mix_row(&src, t))
            .collect()
    }
    #[inline]
    fn terms(&self, j: usize, mut visit: impl FnMut(usize, F)) {
        assert!(j < self.n);
        if self.d == 0 {
            visit(j, F::ONE);
        } else if let Some(source) = &self.source {
            let mut t = Self::row_tape(source, j);
            for _ in 0..self.d {
                visit(t.index(self.n), t.base())
            }
        } else {
            for tap in &self.mix[j * self.d..(j + 1) * self.d] {
                visit(tap.index as usize, tap.c.get());
            }
        }
    }
    #[inline(always)]
    fn factor(s: &[Weight], j: usize) -> F {
        s[j & (s.len() - 1)].get() + F(((j & s.len()) != 0) as u32, 0)
    }
    pub fn eval(&self, index: usize, point: &[E]) -> E {
        assert_eq!(point.len(), self.k.ilog2() as usize);
        if !self.diagonal.is_empty() {
            return self.diagonal_batch(&[index], &[E::ONE], point);
        }
        let mut z = E::ZERO;
        self.terms(index, |j, c| {
            let mut y = E::from(c);
            for (s, &t) in self.slopes.iter().rev().zip(point) {
                y = y * (E::ONE + t * (Self::factor(s, j) - F::ONE));
            }
            if self.matrix.is_some() {
                let tensor = crate::fold::eq(&point[self.slopes.len()..]);
                z += y * self.base_eval(j, &tensor);
                return;
            }
            let mut r = self.roots[j & (self.roots.len() - 1)];
            for &t in point[self.slopes.len()..].iter().rev() {
                y = y * (E::ONE + t * (r - F::ONE));
                r = r * r;
            }
            z += y;
        });
        z
    }

    /// Dot product of eta with the sampled generator-row MLEs. The low
    /// factors repeat across the taps. Compute a shared table for them,
    /// leaving four high factors per queried mother row in the tails.
    pub fn eval_batch(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(ids.len(), eta.len());
        assert_eq!(point.len(), self.k.ilog2() as usize);
        if !self.diagonal.is_empty() {
            return self.diagonal_batch(ids, eta, point);
        }
        if self.b == self.k && self.d != 0 && self.k >= 64 && ids.len() > 1 {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            if self.matrix.is_none() {
                return self.eval_avx_rs(ids, eta, point);
            }
            // A term at root r factors over input bits. The factors from bit
            // four up only depend on the root index modulo n/16. Build their
            // products in a doubling table, including the two signs per step.
            let f = self.n / self.k;
            let mut prod = vec![E::ONE; self.n / 16];
            let mut len = f;
            for &t in &point[..point.len() - 4] {
                let step = self.n / (2 * len);
                let (a, b) = prod.split_at_mut(len);
                for (j, (x, y)) in a.iter_mut().zip(b).enumerate() {
                    let v = *x * t;
                    let mid = *x - v;
                    let w = v * self.roots[j * step];
                    *x = mid + w;
                    *y = mid - w;
                }
                len *= 2;
            }
            debug_assert_eq!(len, prod.len());
            let mut out = E::ZERO;
            for (&j, &e) in ids.iter().zip(eta) {
                let mut subtotal = E::ZERO;
                self.terms(j, |i, c| {
                    let mut v = prod[i & (len - 1)];
                    for (b, &t) in point.iter().rev().take(4).enumerate() {
                        v *= E::ONE + t * (self.roots[(i << b) & (self.n - 1)] - F::ONE);
                    }
                    subtotal += v * c;
                });
                out += subtotal * e;
            }
            return out;
        }
        if self.d == 0 || self.slopes.len() < 4 || ids.len() <= 1 {
            return ids
                .iter()
                .zip(eta)
                .fold(E::ZERO, |z, (&i, &e)| z + e * self.eval(i, point));
        }
        let low_len = self.n / 16;
        let low_layers = self.slopes.len() - 4;
        let mut table = vec![E::ZERO; low_len];
        // b=4. The low coefficient bits have factors r and r^2.
        let q = point.len();
        if self.matrix.is_some() {
            let tensor = crate::fold::eq(&point[q - 2..]);
            for (j, y) in table[..self.roots.len()].iter_mut().enumerate() {
                *y = self.base_eval(j, &tensor)
            }
        } else {
            for (&r, y) in self.roots.iter().zip(&mut table) {
                *y = (E::ONE + point[q - 1] * (r - F::ONE))
                    * (E::ONE + point[q - 2] * (r * r - F::ONE));
            }
        }
        for (s, &t) in self.slopes[..low_layers]
            .iter()
            .zip(point[4..q - 2].iter().rev())
        {
            let (a, b) = table.split_at_mut(s.len());
            for ((x, y), &c) in a.iter_mut().zip(b).zip(s) {
                // The high branch has slope c+1, so these two children
                // share one expensive extension-field product.
                let v = *x * t;
                *x += v * (c.get() - F::ONE);
                *y = *x + v;
            }
        }
        let mut result = E::ZERO;
        for (&j, &e) in ids.iter().zip(eta) {
            let mut subtotal = E::ZERO;
            self.terms(j, |i, c| {
                let mut y = table[i & (low_len - 1)];
                for bit in 0..4 {
                    let s = &self.slopes[self.slopes.len() - 1 - bit];
                    y *= E::ONE + point[bit] * (Self::factor(s, i) - F::ONE);
                }
                subtotal += y * c;
            });
            result += subtotal * e;
        }
        result
    }

    // Scatter into the mother matrix. Apply each layer's transpose from
    // the top down, and transpose the FFT and its input replication.
    pub fn add_rows(&self, w: &mut [E], indices: &[usize], eta: &[E]) {
        if !self.diagonal.is_empty() {
            return self.diagonal_add(w, indices, eta);
        }
        assert_eq!(w.len(), self.k);
        assert_eq!(indices.len(), eta.len());
        let mut v = vec![E::ZERO; self.n];
        for (&j, &y) in indices.iter().zip(eta) {
            self.terms(j, |i, c| v[i] += y * c);
        }
        let block = (if self.d == 0 { 8192 } else { 2048 })
            .max(self.roots.len())
            .min(self.n);
        let early = (block / self.roots.len()).ilog2() as usize;
        #[inline]
        fn descend(v: &mut [E], s: &[Weight]) {
            for pair in v.chunks_exact_mut(2 * s.len()) {
                let (a, b) = pair.split_at_mut(s.len());
                for ((u, v), &c) in a.iter_mut().zip(b).zip(s) {
                    if *u == E::ZERO && *v == E::ZERO {
                        continue;
                    }
                    *u += *v;
                    *v += *u * c.get();
                }
            }
        }
        for s in self.slopes[early..].iter().rev() {
            descend(&mut v, s);
        }
        let f = self.n / self.k;
        v.par_chunks_exact_mut(block)
            .zip(w.par_chunks_exact_mut(block / f))
            .for_each(|(piece, part)| {
                for s in self.slopes[..early].iter().rev() {
                    descend(piece, s);
                }
                for t in self.tw.iter().rev() {
                    transposed_layer(piece, t, block == self.n);
                }
                for (seed, dst) in piece
                    .chunks_exact(self.roots.len())
                    .zip(part.chunks_exact_mut(self.b))
                {
                    if self.matrix.is_some() {
                        self.base_adj(seed, dst);
                        continue;
                    }
                    for (i, row) in seed.chunks_exact(f).enumerate() {
                        let ix = i.reverse_bits() >> (usize::BITS - self.b.ilog2());
                        for &x in row {
                            dst[ix] += x;
                        }
                    }
                }
            });
    }
    pub(crate) fn selected(&self, ids: &[usize], eta: &[E], s: &[E], mode: u8) -> E {
        if self.d == 0 && self.matrix.is_some() {
            return self.direct_batch(ids, eta, s);
        }
        if self.b == 4 && self.d != 0 && self.slopes.len() >= 4 {
            if mode == 2 && self.matrix.is_none() {
                return self.sampled(ids, eta, s);
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            if mode == 1 || mode == 3 {
                return self.eval_avx(ids, eta, s);
            }
        }
        self.eval_batch(ids, eta, s)
    }
    pub(crate) fn terminal_row<const C: usize>(&self, index: usize) -> [F; C] {
        assert_eq!(self.k, C);
        if !self.diagonal.is_empty() {
            return self.diagonal_terminal(index);
        }
        // Combine taps in the smaller field before the C extension products.
        let mut combined = [F::ZERO; C];
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        if self.matrix.is_none() && self.slopes.is_empty() && C % 4 == 0 {
            // Reed-Solomon mother with b = k: four columns of the row per
            // AVX2 word, all taps accumulated before one reduction.
            let m = self.roots.len();
            let mut taps = Vec::with_capacity(self.d.max(1));
            self.terms(index, |j, c| taps.push((j & (m - 1), c)));
            simd::combine(&self.roots, &taps, &mut combined);
            return combined;
        }
        self.terms(index, |j, c| {
            let mut row = [F::ZERO; C];
            if let Some(matrix) = &self.matrix {
                for (y, &a) in row
                    .iter_mut()
                    .zip(matrix.row(j & (self.roots.len() - 1), self.b))
                {
                    *y = c * a;
                }
            } else {
                // roots[i] = omega^i with omega of order m, so the row's
                // powers are table lookups, and the coefficient's Shoup
                // constants make each product two multiplications without a
                // division: independent work instead of a chain of b
                // dependent multiplications.
                let m = self.roots.len();
                let base = j & (m - 1);
                let sc = Shoup::new(c);
                for (i, y) in row[..self.b].iter_mut().enumerate() {
                    *y = sc.times(self.roots[(base * i) & (m - 1)].0);
                }
            }
            let mut n = self.b;
            for s in &self.slopes {
                let t = Self::factor(s, j);
                for i in 0..n {
                    row[n + i] = row[i] * t;
                }
                n *= 2;
            }
            for i in 0..C {
                combined[i] += row[i];
            }
        });
        combined
    }
    pub fn terminal<const C: usize>(&self, index: usize, end: &[E]) -> E {
        assert_eq!(end.len(), C);
        end.iter()
            .zip(self.terminal_row::<C>(index))
            .fold(E::ZERO, |acc, (&a, c)| acc + a * c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn reference(c: &Code, j: usize) -> Vec<F> {
        let mut row = vec![F::ZERO; c.k];
        c.terms(j, |id, coeff| {
            let root = c.roots[id % c.roots.len()];
            for (high, block) in row.chunks_exact_mut(c.b).enumerate() {
                let mut z = coeff;
                for (bit, l) in c.slopes.iter().enumerate() {
                    if high >> bit & 1 != 0 {
                        z = z * (l[id % l.len()].get() + F::from_u32((id / l.len() % 2) as u32));
                    }
                }
                for x in block {
                    *x += z;
                    z = z * root;
                }
            }
        });
        row
    }
    #[test]
    fn scaled_gate_matches_field() {
        let near = F(P - 1, P - 1);
        let mut t = Tape::new(b"CS31-gate");
        for i in 0..100 {
            let f = if i == 0 { near } else { t.base() };
            let x = Weight::new(f);
            assert_eq!(x.get(), f);
            let mut a: [E; 8] = std::array::from_fn(|_| t.ext());
            let mut b: [E; 8] = std::array::from_fn(|_| t.ext());
            b[0] = E(near, F(0, P - 1), F(P - 1, 0));
            let u = a;
            let v = b;
            gate::<_, 8, false>(&mut a, &mut b, x);
            for j in 0..8 {
                assert_eq!(a[j], u[j] + v[j] * f);
                assert_eq!(b[j], a[j] + v[j]);
            }
        }
    }
    #[test]
    fn encoders_and_transposes_match_direct_rows() {
        for (stage, b, d) in [
            (0, 32, 0),
            (0, 512, 0),
            (1, 4, 38),
            (2, 4, 30),
            (3, 4, 26),
            (1, 4096, 0),
            (2, 512, 0),
            (3, 64, 0),
            (1, 4096, 31),
            (2, 512, 25),
            (3, 64, 19),
        ] {
            let mut t = Tape::new(b"CS31-independent");
            let c = if b == SHAPES[stage].2 {
                Code::new(stage, &mut t)
            } else {
                Code::configured(stage, &mut t, false, b, d)
            };
            let ids = [0, c.n - 1, c.n / 3, c.n - 1];
            let eta = t.vector(ids.len());
            let point = t.vector(c.k.ilog2() as usize);
            let x: Vec<E>;
            let y: Vec<E>;
            if stage == 0 {
                let data = (0..c.k * 32).map(|_| t.base()).collect::<Vec<_>>();
                let encoded = c.head(&data);
                x = data[13 * c.k..14 * c.k]
                    .iter()
                    .copied()
                    .map(E::from)
                    .collect();
                y = ids.iter().map(|&j| E::from(encoded[j][13])).collect();
            } else {
                let data = t.vector(c.k * 8);
                let encoded = c.tail(&data);
                x = data[5 * c.k..6 * c.k].to_vec();
                y = ids.iter().map(|&j| encoded[j][5]).collect();
            }
            let mut w = t.vector(c.k);
            let mut want = w.clone();
            let mut optimized = w.clone();
            c.fast_add(&mut optimized, &ids, &eta);
            c.add_rows(&mut w, &ids, &eta);
            assert_eq!(optimized, w);
            for (r, &j) in ids.iter().enumerate() {
                let row = reference(&c, j);
                let mut dot = E::ZERO;
                for i in 0..c.k {
                    dot += x[i] * row[i];
                    want[i] += eta[r] * row[i];
                }
                assert_eq!(dot, y[r], "stage {stage}, row {j}");
                if stage >= 1 {
                    let terminal = match c.k {
                        4096 => c.terminal::<4096>(j, &x),
                        2048 => c.terminal::<2048>(j, &x),
                        512 => c.terminal::<512>(j, &x),
                        256 => c.terminal::<256>(j, &x),
                        _ => c.terminal::<64>(j, &x),
                    };
                    assert_eq!(dot, terminal, "terminal stage {stage}, row {j}");
                }
                let mut v: Vec<_> = row.into_iter().map(E::from).collect();
                for &z in &point {
                    let h = v.len() / 2;
                    for i in 0..h {
                        v[i] = v[i] + (v[i + h] - v[i]) * z;
                    }
                    v.truncate(h);
                }
                assert_eq!(v[0], c.eval(j, &point));
            }
            assert_eq!(w, want);
            let direct = ids
                .iter()
                .zip(&eta)
                .fold(E::ZERO, |z, (&j, &e)| z + e * c.eval(j, &point));
            assert_eq!(c.eval_batch(&ids, &eta, &point), direct);
        }
    }
}
