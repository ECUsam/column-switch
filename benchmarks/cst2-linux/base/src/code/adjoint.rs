//! Apply a small linear combination of queried rows without constructing the
//! entire mother word for the paired code. All arithmetic is exact.
use super::*;

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
fn prepare_low(lo: [F; 16]) -> [F; 16] {
    lo
}
#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
fn add_low(dst: &mut [E; 16], y: E, lo: &[F; 16]) {
    for (z, &c) in dst.iter_mut().zip(lo) {
        *z += y * c;
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
type Low = [[[u32; 4]; 3]; 12];
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
fn prepare_low(lo: [F; 16]) -> Low {
    let coeff = lo.map(Weight::new);
    // Four adjacent F components cross a boundary between successive E's.
    std::array::from_fn(|i| {
        let c: [Weight; 4] = std::array::from_fn(|j| coeff[(4 * i + j) / 3]);
        [c.map(|t| t.a), c.map(|t| t.b), c.map(|t| t.nb)]
    })
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
fn add_low(dst: &mut [E; 16], y: E, lo: &Low) {
    use std::arch::x86_64::*;
    const {
        assert!(size_of::<E>() == 24 && size_of::<F>() == 8);
    }
    // SAFETY: E,F are repr(C) and contain six canonical contiguous limbs.
    // Twelve disjoint 32-byte accesses cover dst. Each coefficient load is
    // exactly one [u32;4]. 2p² < p*2^32, so the signed Montgomery residue
    // lies in (-p,p) and one conditional correction suffices.
    unsafe {
        let y = limbs(y);
        let s: [__m256i; 3] = std::array::from_fn(|j| {
            let v: [u32; 8] = std::array::from_fn(|i| y[(j * 8 + i) % 6]);
            _mm256_loadu_si256(v.as_ptr().cast())
        });
        let p = _mm256_set1_epi32(P as i32);
        let inv = _mm256_set1_epi32(2u32.wrapping_sub(P) as i32);
        let red = |x| _mm256_sub_epi64(x, _mm256_mul_epu32(_mm256_mul_epu32(x, inv), p));
        for (i, c) in lo.iter().enumerate() {
            let x = s[i % 3];
            let y = _mm256_srli_epi64::<32>(x);
            let [a, b, d] = c.map(|v| _mm256_cvtepu32_epi64(_mm_loadu_si128(v.as_ptr().cast())));
            let r = red(_mm256_add_epi64(
                _mm256_mul_epu32(x, a),
                _mm256_mul_epu32(y, d),
            ));
            let t = red(_mm256_add_epi64(
                _mm256_mul_epu32(y, a),
                _mm256_mul_epu32(x, b),
            ));
            let z = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(r), t);
            let z = _mm256_min_epu32(z, _mm256_add_epi32(z, p));
            let ptr = dst.as_mut_ptr().cast::<__m256i>().add(i);
            let v = _mm256_add_epi32(z, _mm256_loadu_si256(ptr));
            _mm256_storeu_si256(ptr, _mm256_min_epu32(v, _mm256_sub_epi32(v, p)));
        }
    }
}

impl Code {
    /// Accumulate G^T S^T eta in w, including repeated indices.
    pub fn fast_add(&self, w: &mut [E], indices: &[usize], eta: &[E]) {
        if !self.diagonal.is_empty() {
            return self.diagonal_add(w, indices, eta);
        }
        assert_eq!(w.len(), self.k);
        assert_eq!(indices.len(), eta.len());
        if indices.is_empty() {
            return;
        }
        if self.d == 0
            && self.matrix.is_some()
            && self.b % 4 == 0
            && self.roots.len() <= 256
            && indices.len() >= self.roots.len() / 2
            && indices.len() <= 256
            && self.slopes.len() >= 4
        {
            self.grouped_direct(w, indices, eta);
            return;
        }
        if self.d == 0 && self.b % 4 == 0 && eta.len() <= 256 {
            self.paired_add(w, indices, eta);
        } else if self.d != 0 && self.b == 4 && self.slopes.len() >= 2 {
            self.mixed_add(w, indices, eta);
        } else {
            self.add_rows(w, indices, eta);
        }
    }

    /// The direct code uses the same seed row for all addresses j mod m.
    /// Sum their weighted terms before the dense part of the transpose.
    fn grouped_direct(&self, w: &mut [E], ids: &[usize], eta: &[E]) {
        const R: usize = 16;
        let mat = self.matrix.as_ref().unwrap();
        let m = self.roots.len();
        assert!(ids.iter().all(|&i| i < self.n));
        let b = self.b;
        let mut keys = ids.iter().map(|j| j & (m - 1)).collect::<Vec<_>>();
        keys.sort_unstable();
        keys.dedup();
        // Detect unit rows from the actual coefficients; all other rows
        // go through the prime-field matrix product.
        let mut dense = Vec::new();
        let mut addr = vec![0; m];
        for r in keys {
            let row = mat.row(r, b);
            assert!(row.iter().all(|x| x.1 == 0));
            if let Some(j) = row
                .iter()
                .position(|&x| x == F::ONE)
                .filter(|_| row.iter().filter(|&&x| x != F::ZERO).count() == 1)
            {
                addr[r] = j;
            } else {
                addr[r] = b + dense.len();
                dense.push(r);
            }
        }
        let mut coeff = Vec::with_capacity(b / 4);
        for t in (0..b).step_by(4) {
            let mut group = Vec::<[u32; 4]>::new();
            for &r in &dense {
                let row = mat.row(r, b);
                group.push(std::array::from_fn(|j| row[t + j].0));
            }
            coeff.push(group);
        }
        let plan = ids
            .iter()
            .zip(eta)
            .map(|(&j, &a)| {
                let s = &self.slopes;
                let mut lo = [F::ONE; R];
                for (i, c) in s[..4].iter().enumerate() {
                    let v = Self::factor(c, j);
                    for t in 0..1 << i {
                        lo[t + (1 << i)] = lo[t] * v;
                    }
                }
                let hi = s[4..]
                    .iter()
                    .map(|c| Self::factor(c, j))
                    .collect::<Vec<_>>();
                (addr[j & (m - 1)], a, hi, prepare_low(lo))
            })
            .collect::<Vec<_>>();
        w.par_chunks_exact_mut(R * b)
            .enumerate()
            .for_each(|(block, dst)| {
                let mut buckets = vec![[E::ZERO; R]; b + dense.len()];
                for (idx, y, high, low) in &plan {
                    let mut v = F::ONE;
                    let mut mask = block;
                    while mask != 0 {
                        v = v * high[mask.trailing_zeros() as usize];
                        mask &= mask - 1;
                    }
                    add_low(&mut buckets[*idx], *y * v, low);
                }
                let mut left = vec![E::ZERO; dense.len()];
                for (i, word) in dst.chunks_exact_mut(b).enumerate() {
                    for (x, bucket) in word.iter_mut().zip(&buckets) {
                        *x += bucket[i];
                    }
                    for (z, bucket) in left.iter_mut().zip(&buckets[b..]) {
                        *z = bucket[i];
                    }
                    for (out, xs) in word.chunks_exact_mut(4).zip(&coeff) {
                        dot4(out, xs, &left);
                    }
                }
            });
    }

    pub(crate) fn direct_batch(&self, ids: &[usize], eta: &[E], point: &[E]) -> E {
        if !self.diagonal.is_empty() {
            return self.diagonal_batch(ids, eta, point);
        }
        if self.matrix.is_none() || self.d != 0 || ids.len() <= 1 {
            return self.eval_batch(ids, eta, point);
        }
        assert_eq!(ids.len(), eta.len());
        assert_eq!(point.len(), self.k.ilog2() as usize);
        let l = self.slopes.len();
        let tensor = crate::fold::eq(&point[l..]);
        let mask = self.roots.len() - 1;
        // Share the low tensor across all terms, and one base evaluation
        // per distinct residue when the table is short.
        let mut memo = vec![None; self.roots.len().min(256)];
        let mut total = E::ZERO;
        for (&i, &a) in ids.iter().zip(eta) {
            assert!(i < self.n);
            let mut x = match memo.get_mut(i & mask) {
                Some(slot) => *slot.get_or_insert_with(|| self.base_eval(i, &tensor)),
                None => self.base_eval(i, &tensor),
            };
            for (s, &r) in self.slopes.iter().rev().zip(point) {
                x *= E::ONE + r * (Self::factor(s, i) - F::ONE);
            }
            total += a * x;
        }
        total
    }

    fn paired_add(&self, w: &mut [E], ids: &[usize], eta: &[E]) {
        assert!(ids.iter().all(|&j| j < self.n));
        let q = ids.len();
        let mask = self.roots.len() - 1;
        // roots[i] = omega^i in Fp. Store four consecutive powers per
        // query together, with queries contiguous in the inner product.
        let mut powers = vec![[0u32; 4]; self.b / 4 * q];
        powers
            .par_chunks_exact_mut(q)
            .enumerate()
            .for_each(|(t, tile)| {
                for (x, &j) in tile.iter_mut().zip(ids) {
                    *x = if let Some(mat) = &self.matrix {
                        let row = mat.row(j & mask, self.b);
                        std::array::from_fn(|i| row[4 * t + i].0)
                    } else {
                        std::array::from_fn(|i| self.roots[(j * (4 * t + i)) & mask].0)
                    };
                }
            });
        let factors: Vec<Vec<F>> = self
            .slopes
            .iter()
            .map(|s| ids.iter().map(|&j| Self::factor(s, j)).collect())
            .collect();

        // Each worker expands only its own contiguous subtree. The high
        // bits are fixed by the block number, the remaining bits double
        // the number of partial products at each step.
        let rows = (512 / self.b).max(1).min(self.k / self.b);
        let depth = rows.ilog2() as usize;
        w.par_chunks_exact_mut(rows * self.b)
            .enumerate()
            .for_each(|(block, dst)| {
                let mut weights = vec![E::ZERO; rows * q];
                weights[..q].copy_from_slice(eta);
                let mut bits = block;
                while bits != 0 {
                    let s = &factors[depth + bits.trailing_zeros() as usize];
                    for (x, &c) in weights[..q].iter_mut().zip(s) {
                        *x = if self.prime { *x * F(c.0, 0) } else { *x * c };
                    }
                    bits &= bits - 1;
                }
                for (i, s) in factors[..depth].iter().enumerate() {
                    let (left, right) = weights.split_at_mut(q << i);
                    for (src, out) in left.chunks_exact(q).zip(right.chunks_exact_mut(q)) {
                        for ((x, &y), &c) in out.iter_mut().zip(src).zip(s) {
                            *x = if self.prime { y * F(c.0, 0) } else { y * c };
                        }
                    }
                }
                for (row, coeff) in dst.chunks_exact_mut(self.b).zip(weights.chunks_exact(q)) {
                    for (out, xs) in row.chunks_exact_mut(4).zip(powers.chunks_exact(q)) {
                        dot4(out, xs, coeff);
                    }
                }
            });
    }

    fn mixed_add(&self, w: &mut [E], ids: &[usize], eta: &[E]) {
        // Expand the two sparsest levels directly from the taps. An
        // incoming term contributes [1,a,b,ab] in natural coefficient order.
        let l = self.slopes.len() - 2;
        let stride = self.n / 4;
        let mut v = vec![E::ZERO; self.n];
        for (&j, &y) in ids.iter().zip(eta) {
            self.terms(j, |i, c| {
                let a = Self::factor(&self.slopes[l], i);
                let b = Self::factor(&self.slopes[l + 1], i);
                let u = y * c;
                let ua = u * a;
                let p = i & (stride - 1);
                v[p] += u;
                v[p + stride] += ua;
                v[p + 2 * stride] += u * b;
                v[p + 3 * stride] += ua * b;
            });
        }
        #[inline]
        fn descend(v: &mut [E], s: &[Weight]) {
            for pair in v.chunks_exact_mut(2 * s.len()) {
                let (left, right) = pair.split_at_mut(s.len());
                for ((x, y), &a) in left.iter_mut().zip(right).zip(s) {
                    *x += *y;
                    *y += *x * a.get();
                }
            }
        }
        let f = self.n / self.k;
        let block = 2048.min(stride).max(self.roots.len());
        let early = (block / self.roots.len()).ilog2() as usize;
        for s in self.slopes[early..l].iter().rev() {
            descend(&mut v, s);
        }
        v.par_chunks_exact_mut(block)
            .zip(w.par_chunks_exact_mut(block / f))
            .for_each(|(piece, dst)| {
                for s in self.slopes[..early].iter().rev() {
                    descend(piece, s);
                }
                // Fuse both FFT transpose layers, bit reversal and reduction
                // across the f input copies. All twiddles are in Fp.
                for (word, out) in piece.chunks_exact(4 * f).zip(dst.chunks_exact_mut(4)) {
                    if self.matrix.is_some() {
                        self.base_adj(word, out);
                        continue;
                    }
                    let mut sum = [E::ZERO; 4];
                    for i in 0..f {
                        let a = word[i];
                        let b = word[i + f];
                        let c = word[i + 2 * f];
                        let d = word[i + 3 * f];
                        let x = (a - c) * F(self.roots[i].0, 0);
                        let y = (b - d) * F(self.roots[i + f].0, 0);
                        let r2 = F(self.roots[2 * i].0, 0);
                        sum[0] += (a + c) + (b + d);
                        sum[1] += x + y;
                        sum[2] += ((a + c) - (b + d)) * r2;
                        sum[3] += (x - y) * r2;
                    }
                    for (x, y) in out.iter_mut().zip(sum) {
                        *x += y;
                    }
                }
            });
    }
}

#[inline(always)]
fn limbs(E(F(a, b), F(c, d), F(e, f)): E) -> [u32; 6] {
    [a, b, c, d, e, f]
}

#[inline(always)]
fn join([a, b, c, d, e, f]: [u32; 6]) -> E {
    E(F(a, b), F(c, d), F(e, f))
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline]
pub(crate) fn dot4(dst: &mut [E], xs: &[[u32; 4]], ys: &[E]) {
    // Each dot product is below 256 * 2^62.
    let mut sum = [[0u128; 6]; 4];
    for (x, &y) in xs.iter().zip(ys) {
        for (row, &r) in sum.iter_mut().zip(x) {
            for (s, v) in row.iter_mut().zip(limbs(y)) {
                *s += (r as u64 * v as u64) as u128;
            }
        }
    }
    for (z, row) in dst.iter_mut().zip(sum) {
        *z += join(row.map(|s| (s % P as u128) as u32));
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
pub(crate) fn dot4(dst: &mut [E], xs: &[[u32; 4]], ys: &[E]) {
    use std::arch::x86_64::*;
    // SAFETY: AVX2 is enabled for this target. Each unaligned load reads
    // one [u32;4] and each unaligned store writes exactly one [u64;4].
    unsafe {
        let mut lo = [_mm256_setzero_si256(); 6];
        let mut hi = lo;
        for (x4, y4) in xs.chunks(4).zip(ys.chunks(4)) {
            for (x, &y) in x4.iter().zip(y4) {
                let r = _mm256_cvtepu32_epi64(_mm_loadu_si128(x.as_ptr().cast()));
                for (s, v) in lo.iter_mut().zip(limbs(y)) {
                    *s = _mm256_add_epi64(*s, _mm256_mul_epu32(r, _mm256_set1_epi32(v as i32)));
                }
            }
            // 4*(P-1)^2 + (2^32-1) fits u64. Keep the carry in a
            // separate accumulator (at most 38 bits for 256 terms).
            for j in 0..6 {
                hi[j] = _mm256_add_epi64(hi[j], _mm256_srli_epi64::<32>(lo[j]));
                lo[j] = _mm256_and_si256(lo[j], _mm256_set1_epi64x(0xffff_ffff));
            }
        }
        let mut low = [[0u64; 4]; 6];
        let mut high = low;
        for j in 0..6 {
            _mm256_storeu_si256(low[j].as_mut_ptr().cast(), lo[j]);
            _mm256_storeu_si256(high[j].as_mut_ptr().cast(), hi[j]);
        }
        const MOD: u64 = P as u64;
        const RADIX: u64 = (1u64 << 32) % MOD;
        for (i, z) in dst.iter_mut().enumerate() {
            *z += join(std::array::from_fn(|j| {
                ((low[j][i] + (high[j][i] % MOD) * RADIX) % MOD) as u32
            }));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grouped_direct_and_cached_mle() {
        let mut t = Tape::new(b"direct-base-collision");
        for (stage, n, b, q, p) in [
            (0, 131072, 16, 136, false),
            (0, 131072, 16, 162, true),
            (0, 131072, 8, 145, false),
            (1, 32768, 16, 86, false),
            (2, 8192, 8, 67, false),
        ] {
            let c = Code::cauchy(stage, &mut t, false, b, 0, n, p);
            let mut ids = vec![0, 0, b - 1, b, n - 1, n - 1];
            ids.extend((ids.len()..q).map(|_| t.index(n)));
            let eta = t.vector(q);
            let mut a = t.vector(c.k);
            let mut z = a.clone();
            c.paired_add(&mut a, &ids, &eta);
            c.fast_add(&mut z, &ids, &eta);
            assert_eq!(a, z);
            let r = t.vector(c.k.ilog2() as usize);
            assert_eq!(c.eval_batch(&ids, &eta, &r), c.direct_batch(&ids, &eta, &r));
        }
    }

    #[test]
    fn sampled_matches_full_transpose() {
        for stage in 0..4 {
            let mut t = Tape::new(b"cs31x-adjoint");
            let c = Code::build(stage, &mut t, true);
            let mut ids = vec![0, c.n - 1, c.n / 2, c.n - 1];
            ids.extend((0..79).map(|_| t.index(c.n)));
            let eta = t.vector(ids.len());
            let mut got = t.vector(c.k);
            let mut want = got.clone();
            c.fast_add(&mut got, &[], &[]);
            c.fast_add(&mut got, &ids, &eta);
            c.add_rows(&mut want, &ids, &eta);
            assert_eq!(got, want, "stage {stage}");
        }
    }

    #[test]
    fn maximal_prime_dot_carries() {
        let m = F(P - 1, P - 1);
        let mut out = [E::ONE; 4];
        dot4(&mut out, &[[P - 1; 4]; 256], &[E(m, m, m); 256]);
        let z = F(256, 256);
        assert_eq!(out, [E::ONE + E(z, z, z); 4]);
    }
}
