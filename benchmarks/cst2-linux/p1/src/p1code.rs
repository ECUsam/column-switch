//! Two 6x linear head encoders. A column holds the 64 independent B rows.
//! F is just a pair of adjacent limbs in the Merkle payload.
//! Reproducible benchmarks derive the setup from a domain-separated BLAKE3
//! XOF. The distance theorem itself assumes uniform independent parameters.
use crate::field::{E, F, P};
use rayon::prelude::*;
use std::mem::size_of;

const K: usize = 1 << 14;
const N: usize = 6 * K;
const BLOCK: usize = 2048;
type Lane = [u32; 8];
type Col = [Lane; 8];

#[derive(Clone, Copy)]
struct Tap {
    j: u32,
    w: u32,
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    shoup: u32,
}
impl Tap {
    fn new(j: u32, w: u32) -> Self {
        Self {
            j,
            w,
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            shoup: (((w as u64) << 32) / P as u64) as u32,
        }
    }
}

// One stream, in this order: input shuffle, intermediate shuffle, first
// weights, second weights. Even the punctured suffix receives fresh weights.
struct Setup {
    rdr: blake3::OutputReader,
    data: [u8; 4096],
    pos: usize,
}
impl Setup {
    fn new(seed: [u8; 32], taylor: bool) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"CST2/P1/head-6x/v1");
        h.update(&P.to_le_bytes());
        h.update(&[taylor as u8]);
        h.update(&seed);
        Self {
            rdr: h.finalize_xof(),
            data: [0; 4096],
            pos: 4096,
        }
    }
    fn sample(&mut self, n: u32) -> u32 {
        let lo = n.wrapping_neg() % n;
        loop {
            if self.pos == 4096 {
                self.rdr.fill(&mut self.data);
                self.pos = 0;
            }
            let x = u32::from_le_bytes(self.data[self.pos..self.pos + 4].try_into().unwrap());
            self.pos += 4;
            if x >= lo {
                return x % n;
            }
        }
    }
    fn taps(&mut self, n: usize, k: usize) -> Vec<Tap> {
        let mut a: Vec<_> = (0..n).map(|i| Tap::new((i % k) as u32, 1)).collect();
        for i in (1..n).rev() {
            let j = self.sample(i as u32 + 1) as usize;
            a.swap(i, j);
        }
        a
    }
}

#[inline(always)]
fn limbs(E(F(a, b), F(c, d), F(e, f)): E) -> Lane {
    [a, b, c, d, e, f, 0, 0]
}
#[inline(always)]
fn ext([a, b, c, d, e, f, _, _]: Lane) -> E {
    E(F(a, b), F(c, d), F(e, f))
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod vector {
    use super::*;
    use std::arch::x86_64::*;
    // SAFETY: the whole module is compiled only with AVX2, and each
    // transmute is a by-value reinterpretation of eight initialized u32s.
    #[inline(always)]
    pub(super) fn add(x: Lane, y: Lane) -> Lane {
        unsafe {
            let p = _mm256_set1_epi32(P as i32);
            let v = _mm256_add_epi32(
                std::mem::transmute::<Lane, __m256i>(x),
                std::mem::transmute::<Lane, __m256i>(y),
            );
            std::mem::transmute::<__m256i, Lane>(_mm256_min_epu32(v, _mm256_sub_epi32(v, p)))
        }
    }
    #[inline(always)]
    pub(super) fn mul(x: Lane, t: Tap) -> Lane {
        // Shoup quotient has error at most one. Since 2p < 2^32,
        // one unsigned correction suffices for all eight lanes.
        unsafe {
            let x = std::mem::transmute::<Lane, __m256i>(x);
            let p = _mm256_set1_epi32(P as i32);
            let w = _mm256_set1_epi32(t.w as i32);
            let s = _mm256_set1_epi32(t.shoup as i32);
            let ev = _mm256_mul_epu32(x, s);
            let od = _mm256_mul_epu32(_mm256_srli_epi64::<32>(x), s);
            let q = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(ev), od);
            let v = _mm256_sub_epi32(_mm256_mullo_epi32(x, w), _mm256_mullo_epi32(q, p));
            std::mem::transmute::<__m256i, Lane>(_mm256_min_epu32(v, _mm256_sub_epi32(v, p)))
        }
    }
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
mod vector {
    use super::*;
    #[inline(always)]
    pub(super) fn add(x: Lane, y: Lane) -> Lane {
        std::array::from_fn(|i| {
            let z = x[i] + y[i];
            z.min(z.wrapping_sub(P))
        })
    }
    #[inline(always)]
    pub(super) fn mul(x: Lane, t: Tap) -> Lane {
        x.map(|a| (a as u64 * t.w as u64 % P as u64) as u32)
    }
}
use vector::{add, mul};

pub(crate) struct Linear {
    first: Vec<Tap>,
    second: Vec<Tap>,
    inverse: Vec<Tap>,
    taylor: bool,
}

// A=sum x*(Rw mod P)<3P^2<R^2, R=2^32. Q=lo(A)/P mod R.
// A/R mod P = hi(A)-hi(QP). hi(A)<1.5P, one correction suffices.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline(always)]
fn triple(acc: &mut Col, src: &[Col], taps: &[Tap]) {
    use std::arch::x86_64::*;
    const {
        assert!((P - 1).wrapping_mul(P - 1) == 0);
    }
    let ts = [taps[0], taps[1], taps[2]];
    let rows = ts.map(|t| &src[t.j as usize]);
    // SAFETY: AVX2 is a compile-time feature. Each value has 8 initialized lanes.
    unsafe {
        let p = _mm256_set1_epi32(P as i32);
        let inv = _mm256_set1_epi32(2i32.wrapping_sub(P as i32));
        let ws = ts.map(|t| _mm256_set1_epi32((((t.w as u64) << 32) % (P as u64)) as i32));
        for i in 0..8 {
            let mut even = _mm256_setzero_si256();
            let mut odd = even;
            for j in 0..3 {
                let x = std::mem::transmute::<Lane, __m256i>(rows[j][i]);
                even = _mm256_add_epi64(even, _mm256_mul_epu32(x, ws[j]));
                odd = _mm256_add_epi64(odd, _mm256_mul_epu32(_mm256_srli_epi64::<32>(x), ws[j]));
            }
            let lo = _mm256_blend_epi32::<0xaa>(even, _mm256_slli_epi64::<32>(odd));
            let hi = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(even), odd);
            let hi = _mm256_min_epu32(hi, _mm256_sub_epi32(hi, p));
            let q = _mm256_mullo_epi32(lo, inv);
            let qp = _mm256_blend_epi32::<0xaa>(
                _mm256_srli_epi64::<32>(_mm256_mul_epu32(q, p)),
                _mm256_mul_epu32(_mm256_srli_epi64::<32>(q), p),
            );
            let diff = _mm256_sub_epi32(hi, qp);
            let v = _mm256_min_epu32(diff, _mm256_add_epi32(diff, p));
            acc[i] = add(acc[i], std::mem::transmute::<__m256i, Lane>(v));
        }
    }
}
#[inline(always)]
fn hint(src: &[Col], t: &Tap) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    unsafe {
        use std::arch::x86_64::*;
        let ptr = src[t.j as usize].as_ptr().cast::<i8>();
        for i in 0..4 {
            _mm_prefetch::<_MM_HINT_T0>(ptr.add(64 * i));
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    let _ = (src, t);
}

impl Linear {
    pub fn new(seed: [u8; 32], taylor: bool) -> Self {
        let k = if taylor { K + 2 } else { K };
        let d = if taylor { 1 } else { 3 };
        let mut setup = Setup::new(seed, taylor);
        let mut first = setup.taps(6 * k * d, k);
        let mut second = setup.taps(6 * k, 6 * k);
        for x in first.iter_mut().chain(second.iter_mut()) {
            *x = Tap::new(x.j, setup.sample(P - 1) + 1);
        }
        let mut inverse = vec![Tap::new(0, 0); second.len()];
        for (i, &t) in second.iter().enumerate() {
            inverse[t.j as usize] = Tap { j: i as u32, ..t };
        }
        Self {
            first,
            inverse,
            second,
            taylor,
        }
    }
    pub fn bytes(&self) -> usize {
        (self.first.len() + self.second.len() + self.inverse.len()) * size_of::<Tap>()
    }
    pub fn encode(&self, input: &[u32]) -> Vec<[F; 32]> {
        assert_eq!(input.len(), K * 64);
        let offset = if self.taylor { 2 } else { 0 };
        let mut src = vec![[[0u32; 8]; 8]; K + offset];
        // The caller passes checked canonical limbs in row-major order.
        src[offset..]
            .par_chunks_mut(256)
            .enumerate()
            .for_each(|(block, chunk)| {
                for row in 0..64 {
                    let i = row * K + 256 * block;
                    for (dst, &x) in chunk.iter_mut().zip(&input[i..i + 256]) {
                        dst[row / 8][row % 8] = x;
                    }
                }
            });
        if self.taylor {
            let pairs: Vec<_> = input
                .par_chunks_exact(K)
                .map(|row| parity(row.iter().copied().rev()))
                .collect();
            for (r, (a, b)) in pairs.into_iter().enumerate() {
                src[0][r / 8][r % 8] = a;
                src[1][r / 8][r % 8] = b;
            }
        }
        let out = if self.taylor {
            self.encode_inner::<1>(&src)
        } else {
            self.encode_inner::<3>(&src)
        };
        const {
            assert!(size_of::<Col>() == size_of::<[F; 32]>());
            assert!(std::mem::align_of::<Col>() == std::mem::align_of::<[F; 32]>());
        }
        let mut out = std::mem::ManuallyDrop::new(out);
        // SAFETY: Col and [F;32] are equally aligned arrays of 64 initialized
        // u32s, since F is repr(C). Move ownership with the same layout.
        unsafe {
            Vec::from_raw_parts(
                out.as_mut_ptr().cast::<[F; 32]>(),
                out.len(),
                out.capacity(),
            )
        }
    }
    fn encode_inner<const D: usize>(&self, src: &[Col]) -> Vec<Col> {
        let n = self.second.len();
        assert!(n >= N);
        assert_eq!(self.first.len(), D * n);
        // Independent local prefix scans. The next pass folds the first
        // carry into its shuffled read, so it never rewrites the first table.
        let mut a = Vec::<Col>::with_capacity(n);
        a.spare_capacity_mut()[..n]
            .par_chunks_mut(BLOCK)
            .enumerate()
            .for_each(|(i, dst)| {
                let mut acc = [[0u32; 8]; 8];
                let start = i * BLOCK * D;
                for (idx, (out, taps)) in dst
                    .iter_mut()
                    .zip(self.first[start..].chunks_exact(D))
                    .enumerate()
                {
                    if let Some(next) = self.first.get(start + (idx + 8) * D..start + (idx + 9) * D)
                    {
                        for t in next {
                            hint(src, t);
                        }
                    }
                    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
                    if D == 3 {
                        triple(&mut acc, src, taps);
                        out.write(acc);
                        continue;
                    }
                    for tap in taps {
                        let x = &src[tap.j as usize];
                        for j in 0..8 {
                            acc[j] = add(acc[j], mul(x[j], *tap));
                        }
                    }
                    out.write(acc);
                }
            });
        // SAFETY: n*D taps, so every destination above is initialized.
        unsafe { a.set_len(n) }
        let carry = offsets(&a);
        let mut out = Vec::<Col>::with_capacity(N);
        out.spare_capacity_mut()[..N]
            .par_chunks_mut(BLOCK)
            .enumerate()
            .for_each(|(i, dst)| {
                let mut acc = [[0u32; 8]; 8];
                for (idx, (z, &tap)) in dst.iter_mut().zip(&self.second[i * BLOCK..]).enumerate() {
                    if let Some(t) = self.second.get(i * BLOCK + idx + 16) {
                        hint(&a, t);
                    }
                    let j = tap.j as usize;
                    let x = &a[j];
                    let c = &carry[j / BLOCK];
                    for h in 0..8 {
                        acc[h] = add(acc[h], mul(add(x[h], c[h]), tap));
                    }
                    z.write(acc);
                }
            });
        // SAFETY: n >= N, second has n entries. The punctured suffix
        // requires no writes and all N kept outputs were initialized.
        unsafe { out.set_len(N) }
        let carry = offsets(&out);
        out.par_chunks_mut(BLOCK)
            .zip(carry.par_iter())
            .skip(1)
            .for_each(|(chunk, c)| {
                for x in chunk {
                    for h in 0..8 {
                        x[h] = add(x[h], c[h]);
                    }
                }
            });
        out
    }
    // Reverse unpuncturing, suffix scans and weighted scatters. Multiplicity
    // is respected even for repeated ids.
    // The inverse second permutation turns a random scatter of extension
    // elements into a sequential scan with one u8 lookup per position.
    pub fn add(&self, w: &mut [E], ids: &[usize], eta: &[E]) {
        assert_eq!(w.len(), K);
        assert_eq!(ids.len(), eta.len());
        assert!(ids.len() < 256);
        let mut pairs: Vec<_> = ids.iter().copied().zip(eta.iter().copied()).collect();
        pairs.sort_unstable_by_key(|e| e.0);
        let mut buckets = vec![0u8; self.second.len()];
        let mut values = vec![[0u32; 8]; pairs.len() + 1];
        let mut end = N;
        for (i, &(id, e)) in pairs.iter().rev().enumerate() {
            assert!(id < N);
            if id + 1 < end {
                buckets[id + 1..end].fill(i as u8);
            }
            values[i + 1] = add(values[i], limbs(e));
            end = id + 1;
        }
        buckets[..end].fill(pairs.len() as u8);
        if self.taylor {
            self.scatter::<1>(w, &buckets, &values)
        } else {
            self.scatter::<3>(w, &buckets, &values)
        }
    }
    fn scatter<const D: usize>(&self, w: &mut [E], buckets: &[u8], values: &[Lane]) {
        let off = if D == 1 { 2 } else { 0 };
        let mut tmp = vec![[0; 8]; K + off];
        let mut b = [0u32; 8];
        for (&inv, taps) in self.inverse.iter().zip(self.first.chunks_exact(D)).rev() {
            let row = mul(values[buckets[inv.j as usize] as usize], inv);
            b = add(b, row);
            for &t in taps {
                let v = &mut tmp[t.j as usize];
                *v = add(*v, mul(b, t));
            }
        }
        let (mut c, delta) = if D == 1 {
            let r = ext(tmp[0]) - ext(tmp[1]);
            (r - ext(tmp[1]), r)
        } else {
            (E::ZERO, E::ZERO)
        };
        for (v, &x) in w.iter_mut().zip(&tmp[off..]) {
            *v += ext(x);
            if D == 1 {
                *v += c;
                c += delta;
            }
        }
    }
    fn scratch<T>(len: usize, run: impl FnOnce(&mut [Lane]) -> T) -> T {
        thread_local! {static TMP:std::cell::RefCell<Vec<Lane>>=const{std::cell::RefCell::new(Vec::new())};}
        TMP.with(|t| {
            let mut tmp = t.borrow_mut();
            tmp.resize(len, [0; 8]);
            run(&mut tmp)
        })
    }
    pub fn eval(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        assert_eq!(point.len(), 14);
        assert_eq!(ids.len(), eta.len());
        if self.taylor {
            self.evaluate::<1>(ids, eta, point)
        } else {
            self.evaluate::<3>(ids, eta, point)
        }
    }
    fn evaluate<const D: usize>(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        let off = if D == 1 { 2 } else { 0 };
        let mut weights = vec![[0; 8]; K + off];
        weights[off] = limbs(E::ONE);
        for (j, &q) in point.iter().rev().enumerate() {
            let n = 1 << j;
            let (l, r) = weights[off..off + n * 2].split_at_mut(n);
            for (x, y) in l.iter_mut().zip(r) {
                let a = ext(*x);
                let b = a * q;
                *x = limbs(a - b);
                *y = limbs(b);
            }
        }
        if off != 0 {
            let m = point.iter().fold(E::ZERO, |x, &v| x + x + v);
            weights[0] = limbs(m + E::ONE);
            weights[1] = limbs(E::ZERO - m - E::ONE - E::ONE);
        }
        Self::scratch(self.second.len(), |a| {
            let mut v = [0; 8];
            for (dst, group) in a.iter_mut().zip(self.first.chunks_exact(D)) {
                let product = |t: Tap| mul(weights[t.j as usize], t);
                let z = if D == 3 {
                    add(product(group[0]), add(product(group[1]), product(group[2])))
                } else {
                    product(group[0])
                };
                v = add(v, z);
                *dst = v;
            }
            let mut order: Vec<_> = (0..ids.len()).collect();
            order.sort_unstable_by_key(|&i| ids[i]);
            let mut start = 0;
            let mut sum = [0; 8];
            let mut result = E::ZERO;
            for i in order {
                let id = ids[i];
                assert!(id < N);
                let (steps, rest) = self.second[start..id + 1].as_chunks::<4>();
                let mut t0 = sum;
                let mut t1 = [0; 8];
                let mut t2 = [0; 8];
                let mut t3 = [0; 8];
                let product = |t: Tap| mul(a[t.j as usize], t);
                for &[v0, v1, v2, v3] in steps {
                    t0 = add(t0, product(v0));
                    t1 = add(t1, product(v1));
                    t2 = add(t2, product(v2));
                    t3 = add(t3, product(v3));
                }
                sum = add(add(t0, t1), add(t2, t3));
                for &t in rest {
                    sum = add(sum, product(t));
                }
                result += ext(sum) * eta[i];
                start = id + 1;
            }
            result
        })
    }
}
fn offsets(src: &[Col]) -> Vec<Col> {
    let mut acc = [[0u32; 8]; 8];
    src.chunks(BLOCK)
        .map(|chunk| {
            let c = acc;
            let u = chunk.last().unwrap();
            for j in 0..8 {
                acc[j] = add(acc[j], u[j]);
            }
            c
        })
        .collect()
}
fn parity(row: impl Iterator<Item = u32>) -> (u32, u32) {
    let (mut sum, mut a) = (0u32, 0u32);
    for x in row {
        sum = (sum + x).min((sum + x).wrapping_sub(P));
        a = (a + sum).min((a + sum).wrapping_sub(P));
    }
    let b = (a + sum).min((a + sum).wrapping_sub(P));
    (a, if b == 0 { 0 } else { P - b })
}
#[cfg(test)]
mod tests {
    use super::*;
    fn scalar(c: &Linear, v: &[E]) -> Vec<E> {
        let mut x = Vec::new();
        if c.taylor {
            let mut par = E::ZERO;
            let mut der = E::ZERO;
            for (i, &a) in v.iter().enumerate() {
                par += a * E::from_u32((i + 1) as u32);
                der -= a * E::from_u32((i + 2) as u32);
            }
            x.extend([par, der]);
        }
        x.extend_from_slice(v);
        let mut y = Vec::new();
        let mut a = E::ZERO;
        for g in c.first.chunks_exact(if c.taylor { 1 } else { 3 }) {
            for t in g {
                a += x[t.j as usize] * E::from_u32(t.w)
            }
            y.push(a);
        }
        a = E::ZERO;
        c.second
            .iter()
            .take(N)
            .map(|t| {
                a += y[t.j as usize] * E::from_u32(t.w);
                a
            })
            .collect()
    }
    fn check(taylor: bool) {
        let c = Linear::new([37; 32], taylor);
        let mut rng = Setup::new([22; 32], false);
        let mut base = || rng.sample(P);
        let input: Vec<_> = (0..K * 64)
            .map(|i| match i % 101 {
                0 => 0,
                1 => 1,
                2 => P - 1,
                _ => base(),
            })
            .collect();
        let encoded = c.encode(&input);
        assert_eq!(encoded.len(), N);
        for r in [0, 1, 12, 27, 62, 63] {
            let row: Vec<_> = input[r * K..(r + 1) * K]
                .iter()
                .copied()
                .map(E::from_u32)
                .collect();
            for (v, y) in scalar(&c, &row).into_iter().zip(&encoded) {
                let F(a, b) = y[r / 2];
                assert_eq!(v, E::from_u32(if r % 2 == 0 { a } else { b }));
            }
        }
        let mut sample = || ext([base(), base(), base(), base(), base(), base(), 0, 0]);
        let ids = [N - 1, 17, BLOCK, BLOCK - 1, N / 2, 9, 30444, 0, 10, 17, 0];
        let eta = ids.map(|_| sample());
        let mut w = vec![E::ONE; K];
        c.add(&mut w, &ids, &eta);
        let v: Vec<_> = (0..K).map(|_| sample()).collect();
        let y = scalar(&c, &v);
        let lhs = ids
            .iter()
            .zip(&eta)
            .fold(E::ZERO, |acc, (&i, &e)| acc + y[i] * e);
        let rhs = v
            .iter()
            .zip(&w)
            .fold(E::ZERO, |acc, (&a, &b)| acc + a * (b - E::ONE));
        assert_eq!(lhs, rhs);
        let point: [E; 14] = std::array::from_fn(|_| sample());
        let mut mle: Vec<_> = w.iter().map(|&e| e - E::ONE).collect();
        for &r in &point {
            let n = mle.len() / 2;
            for j in 0..n {
                mle[j] = mle[j] * (E::ONE - r) + mle[j + n] * r;
            }
            mle.truncate(n);
        }
        assert_eq!(mle[0], c.eval(&ids, &eta, &point));
    }
    #[test]
    fn eaa6() {
        check(false)
    }
    #[test]
    fn taylor6() {
        check(true)
    }
}
