//! Diagonal randomization followed by invertible addition gates.
//! In block-major order the encoder is (G^l tensor I_m) D (I_r tensor S),
//! with G = [[1,1],[1,2]]. See diagonal.md for the support argument.
use super::*;

#[inline(always)]
fn apply<T: Symbol, const R: usize>(x: &mut [T; R], c: Weight) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    simd::diagonal(x, c);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        let w = c.get();
        for v in x {
            *v = *v * w;
        }
    }
}
#[inline(always)]
fn combine<T: Symbol, const R: usize>(a: &mut [[T; R]], b: &mut [[T; R]]) {
    debug_assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    simd::additive(a, b);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    for (x, y) in a.iter_mut().zip(b) {
        for i in 0..R {
            x[i] = x[i] + y[i];
            y[i] = x[i] + y[i];
        }
    }
}
fn levels<T: Symbol, const R: usize>(a: &mut [[T; R]], mut m: usize) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    while 8 * m <= a.len() {
        for block in a.chunks_exact_mut(8 * m) {
            let mut spans = block.chunks_exact_mut(m);
            simd::octet(std::array::from_fn(|_| spans.next().unwrap()));
        }
        m *= 8;
    }
    while m < a.len() {
        for block in a.chunks_exact_mut(2 * m) {
            let (x, y) = block.split_at_mut(m);
            combine(x, y);
        }
        m *= 2;
    }
}
pub(super) fn elements(v: &mut [E], m: usize) {
    assert!(m % 4 == 0 && v.len() % m == 0);
    let (rows, rest) = v.as_chunks_mut::<4>();
    assert!(rest.is_empty());
    levels(rows, m / 4);
}
impl Code {
    pub(crate) fn dense(stage: usize, t: &mut Tape, n: usize, b: usize) -> Self {
        let k = 16384 >> (3 * stage);
        assert!(matches!(b, 8 | 16) && k % b == 0 && n % k == 0 && n.is_power_of_two());
        let m = n / (k / b);
        let mut diagonal = vec![Weight::new(F::ZERO); n * b];
        // Each fixed-size tranche uses a separate stream of uniform field
        // elements. The row order and stream numbers are part of the profile.
        t.absorb(18, &[]);
        diagonal
            .par_chunks_mut(4096)
            .enumerate()
            .for_each(|(i, dst)| {
                let mut src = t.clone();
                src.absorb(19, &(i as u32).to_le_bytes());
                for w in dst {
                    *w = Weight::new(src.base());
                }
            });
        Self {
            matrix: None,
            k,
            n,
            b,
            d: 0,
            diagonal,
            prime: false,
            roots: vec![F::ZERO; m],
            tw: vec![],
            slopes: vec![],
            mix: vec![],
            source: None,
        }
    }
    pub(crate) fn diagonal(stage: usize, t: &mut Tape, split: bool, n: usize, b: usize) -> Self {
        let k = 16384 >> (3 * stage);
        let m = b * (n / k);
        assert!(k % b == 0 && n % k == 0 && n.is_power_of_two());
        assert!(m <= 1024 && m % 4 == 0);
        t.absorb(17, &[]);
        let next = |u: &mut Tape| loop {
            let z = u.base();
            if z != F::ZERO {
                break Weight::new(z);
            }
        };
        let diagonal = if split {
            let mut d = vec![Weight::new(F::ZERO); n];
            d.par_chunks_mut(2048).enumerate().for_each(|(i, out)| {
                let mut u = t.clone();
                u.absorb(20, &(i as u32).to_le_bytes());
                for x in out {
                    *x = next(&mut u);
                }
            });
            d
        } else {
            (0..n).map(|_| next(t)).collect()
        };
        Self {
            matrix: Some(base::Matrix::new(m, b)),
            k,
            n,
            b,
            d: 0,
            diagonal,
            prime: false,
            roots: vec![F::ZERO; m],
            tw: vec![],
            slopes: vec![],
            mix: vec![],
            source: None,
        }
    }
    pub(super) fn diagonal_encode<T: Symbol, const R: usize>(&self, input: &[T]) -> Vec<[T; R]> {
        let m = self.roots.len();
        let block = (self.n / 64).max(m);
        let mut out = Vec::<[T; R]>::with_capacity(self.n);
        assert_eq!(self.n % block, 0);
        assert_eq!(block % m, 0);
        out.spare_capacity_mut()[..self.n]
            .par_chunks_exact_mut(block)
            .enumerate()
            .for_each(|(h, dst)| {
                let start = h * block;
                for (j, word) in dst.chunks_exact_mut(m).enumerate() {
                    if let Some(mat) = &self.matrix {
                        mat.seed(self.b, input, self.k, (start / m + j) * self.b, word);
                    } else {
                        self.dense_seed(input, start / m + j, word);
                    }
                }
                // SAFETY: all block/m complete seeds initialized the whole chunk.
                let piece = unsafe {
                    std::slice::from_raw_parts_mut(dst.as_mut_ptr().cast::<[T; R]>(), block)
                };
                if self.matrix.is_some() {
                    for (x, &c) in piece.iter_mut().zip(&self.diagonal[start..start + block]) {
                        apply(x, c);
                    }
                }
                levels(piece, m);
            });
        // SAFETY: block divides n and every parallel chunk was filled.
        unsafe { out.set_len(self.n) }
        Self::finish(&mut out, block);
        out
    }
    fn finish<T: Symbol, const R: usize>(out: &mut [[T; R]], block: usize) {
        let mut stride = block;
        // One cache-resident task per group of eight equal-width strips.
        const TILE: usize = 64;
        while 8 * stride <= out.len() {
            assert_eq!(stride % TILE, 0);
            let mut work = Vec::with_capacity(out.len() / (8 * TILE));
            for big in out.chunks_exact_mut(8 * stride) {
                let mut rows = big.chunks_exact_mut(stride);
                let mut spans: [_; 8] =
                    std::array::from_fn(|_| rows.next().unwrap().chunks_exact_mut(TILE));
                for _ in 0..stride / TILE {
                    work.push(std::array::from_fn::<_, 8, _>(|i| spans[i].next().unwrap()));
                }
            }
            work.into_par_iter().for_each(|group| {
                #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
                simd::octet(group);
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
                let mut group = group;
                #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
                for w in [1, 2, 4] {
                    for g in group.chunks_exact_mut(2 * w) {
                        let (a, b) = g.split_at_mut(w);
                        for (x, y) in a.iter_mut().zip(b) {
                            combine(x, y);
                        }
                    }
                }
            });
            stride *= 8;
        }
        while stride < out.len() {
            out.par_chunks_exact_mut(2 * stride).for_each(|v| {
                let (a, b) = v.split_at_mut(stride);
                a.par_chunks_mut(256)
                    .zip(b.par_chunks_mut(256))
                    .for_each(|(x, y)| combine(x, y));
            });
            stride *= 2;
        }
    }
    pub(super) fn diagonal_add(&self, w: &mut [E], ids: &[usize], eta: &[E]) {
        assert_eq!(w.len(), self.k);
        assert_eq!(ids.len(), eta.len());
        let m = self.roots.len();
        let b = self.b;
        let mut v = vec![E::ZERO; self.n];
        for (&i, &e) in ids.iter().zip(eta) {
            v[i] += e;
        }
        // The first layers are cache local. Share the three-index kernels
        // with the forward transform, now over groups of four E elements.
        if self.n >= 16384 {
            let piece = (self.n / 32).max(m);
            v.par_chunks_mut(piece).for_each(|u| elements(u, m));
            let (rows, rest) = v.as_chunks_mut::<4>();
            assert!(rest.is_empty());
            Self::finish(rows, piece / 4);
        } else {
            elements(&mut v, m);
        }
        if self.matrix.is_none() {
            return self.dense_adj(&v, w);
        }
        let mat = self.matrix.as_ref().unwrap();
        let cols: Vec<Vec<[u32; 4]>> = (0..b / 4)
            .map(|t| {
                (0..m)
                    .map(|j| {
                        let row = mat.row(j, b);
                        std::array::from_fn(|h| row[t * 4 + h].0)
                    })
                    .collect()
            })
            .collect();
        w.par_chunks_exact_mut(b)
            .zip(v.par_chunks_exact_mut(m))
            .zip(self.diagonal.par_chunks_exact(m))
            .with_min_len(4)
            .for_each(|((dst, ys), diag)| {
                fastdiag::assign(ys, diag);
                for (out, col) in dst.chunks_exact_mut(4).zip(&cols) {
                    for (x, y) in col.chunks(256).zip(ys.chunks(256)) {
                        adjoint::dot4(out, x, y);
                    }
                }
            });
    }
    pub(super) fn diagonal_batch(&self, idx: &[usize], eta: &[E], s: &[E]) -> E {
        if self.matrix.is_none() {
            return self.dense_batch(idx, eta, s);
        }
        assert_eq!(idx.len(), eta.len());
        assert_eq!(s.len(), self.k.ilog2() as usize);
        let m = self.roots.len();
        let l = (self.k / self.b).ilog2() as usize;
        let hi = crate::fold::eq(&s[..l]);
        let lo = crate::fold::eq(&s[l..]);
        if idx.len() == 1 {
            let j = idx[0] % m;
            let h = idx[0] / m;
            let mut a = E::ZERO;
            for (i, &x) in hi.iter().enumerate() {
                let d = self.diagonal[i * m + j].get();
                a += x * (d * F(1u32 << (h & i).count_ones(), 0));
            }
            return eta[0] * a * self.base_eval(j, &lo);
        }

        // For sparse batches, only expand paths containing queries. Group
        // by seed row; keep original eta offsets, even for repeated indices.
        if idx.len() <= m * 8 {
            let mut keys: Vec<_> = idx
                .iter()
                .enumerate()
                .map(|(i, &j)| {
                    assert!(j < self.n);
                    (j % m, j / m, i)
                })
                .collect();
            keys.sort_unstable();
            let mut row = vec![E::ZERO; hi.len()];
            let mut taps = vec![self.diagonal[0]; hi.len()];
            let mut result = E::ZERO;
            for queries in keys.chunk_by(|a, b| a.0 == b.0) {
                let j = queries[0].0;
                for (c, block) in taps.iter_mut().zip(self.diagonal.chunks_exact(m)) {
                    *c = block[j];
                }
                row.copy_from_slice(&hi);
                fastdiag::assign(&mut row, &taps);
                result += selected_sum(&mut row, queries, eta, 0) * self.base_eval(j, &lo);
            }
            return result;
        }
        let mut v = vec![E::ZERO; self.n];
        for ((dst, diag), &x) in v
            .chunks_exact_mut(m)
            .zip(self.diagonal.chunks_exact(m))
            .zip(&hi)
        {
            fastdiag::fill(dst, x, diag);
        }
        elements(&mut v, m);
        idx.iter().zip(eta).fold(E::ZERO, |z, (&i, &e)| {
            z + e * v[i] * self.base_eval(i % m, &lo)
        })
    }
    pub(super) fn diagonal_terminal<const C: usize>(&self, i: usize) -> [F; C] {
        let m = self.roots.len();
        let b = self.b;
        let j = i % m;
        if self.matrix.is_none() {
            return std::array::from_fn(|v| {
                let u = v / b;
                let g = F(1u32 << ((i / m) & u).count_ones(), 0);
                g * self.diagonal[(u * m + j) * b + v % b].get()
            });
        }
        let low = self.matrix.as_ref().unwrap().row(j, b);
        let mut result = [F::ZERO; C];
        for (u, dst) in result.chunks_exact_mut(b).enumerate() {
            let g = F(1u32 << ((i / m) & u).count_ones(), 0) * self.diagonal[u * m + j].get();
            for (y, &x) in dst.iter_mut().zip(low) {
                *y = x * g;
            }
        }
        result
    }
}
#[test]
fn diagonal_reference_and_adjoint() {
    let mut t = Tape::new(b"private-wide/unit/diagonal");
    for (stage, n, b) in [
        (0, 65536, 8),
        (0, 65536, 16),
        (1, 32768, 8),
        (2, 8192, 8),
        (2, 16384, 8),
    ] {
        for c in [
            Code::diagonal(stage, &mut t, false, n, b),
            Code::diagonal(stage, &mut t, true, n, b),
            Code::dense(stage, &mut t, n, b),
        ] {
            let ids = [n - 1, 0, 0, 1, 137, 481, n / 2];
            let eta = t.vector(ids.len());
            let x = t.vector(c.k * 8);
            let word = c.tail(&x);
            let mut w = vec![E::ZERO; c.k];
            c.diagonal_add(&mut w, &ids, &eta);
            let p = t.vector(c.k.ilog2() as usize);
            let eq = crate::fold::eq(&p);
            let a = w.iter().zip(eq).fold(E::ZERO, |z, (&x, y)| z + x * y);
            assert_eq!(a, c.diagonal_batch(&ids, &eta, &p));
            assert_eq!(
                a,
                ids.iter()
                    .zip(&eta)
                    .fold(E::ZERO, |z, (&i, &e)| z + e * c.eval(i, &p))
            );
            for r in 0..8 {
                let left = ids
                    .iter()
                    .zip(&eta)
                    .fold(E::ZERO, |z, (&i, &e)| z + e * word[i][r]);
                let right = w
                    .iter()
                    .zip(&x[r * c.k..])
                    .fold(E::ZERO, |z, (&a, &b)| z + a * b);
                assert_eq!(left, right);
            }
            if stage == 2 {
                for &id in &ids {
                    assert_eq!(c.terminal::<256>(id, &x[..256]), word[id][0]);
                }
            }
        }
    }
}

// A leaf (j,h) reads only column j of D and chooses row h of G^tensor.
// Split rows on the high address bit. If a half is never requested, do
// not evaluate or write its result. The query indices here are public.
fn selected_sum(x: &mut [E], queries: &[(usize, usize, usize)], eta: &[E], start: usize) -> E {
    if x.len() <= 8 {
        let mut stride = 1;
        while stride < x.len() {
            for pair in x.chunks_exact_mut(stride * 2) {
                let (a, b) = pair.split_at_mut(stride);
                for (l, r) in a.iter_mut().zip(b) {
                    *l += *r;
                    *r += *l;
                }
            }
            stride *= 2;
        }
        return queries
            .iter()
            .fold(E::ZERO, |s, &(_, h, i)| s + x[h - start] * eta[i]);
    }
    let half = x.len() / 2;
    let mid = start + half;
    let cut = queries.partition_point(|&(_, h, _)| h < mid);
    let (l, r) = x.split_at_mut(half);
    if cut == 0 || cut == queries.len() {
        let high = cut == 0;
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        simd::only_child(l, r, high);
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        for (a, &b) in l.iter_mut().zip(r.iter()) {
            *a += b;
            if high {
                *a += b;
            }
        }
        return selected_sum(l, queries, eta, if high { mid } else { start });
    }
    let (ll, lr) = l.as_chunks_mut::<4>();
    let (rr, rl) = r.as_chunks_mut::<4>();
    assert!(lr.is_empty() && rl.is_empty());
    combine(ll, rr);
    selected_sum(l, &queries[..cut], eta, start) + selected_sum(r, &queries[cut..], eta, mid)
}

#[test]
fn pruned_batch_matches_complete_evaluation() {
    let mut t = Tape::new(b"diagonal/pruned/two-children");
    for (stage, n, b) in [(0, 65536, 8), (0, 65536, 16), (1, 32768, 8), (2, 8192, 8)] {
        let c = Code::diagonal(stage, &mut t, true, n, b);
        let s = t.vector(c.k.ilog2() as usize);
        let m = c.roots.len();
        let mut ids: Vec<_> = (0..134).map(|_| t.index(n)).collect();
        ids.extend([n - 1, 0, 0, n - 1, 0, n - 1]);
        let mut eta = t.vector(ids.len());
        let ans = c.diagonal_batch(&ids, &eta, &s);
        ids.resize(m * 8 + 1, 0);
        eta.resize(ids.len(), E::ZERO);
        assert_eq!(ans, c.diagonal_batch(&ids, &eta, &s));
        assert_eq!(c.diagonal_batch(&[], &[], &s), E::ZERO);
    }
}
