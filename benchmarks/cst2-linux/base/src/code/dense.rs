//! Independent dense seed blocks. Row j in block h occupies
//! diagonal[(h*m + j)*b .. (h*m + j+1)*b]. All coefficients can be zero.
use super::*;
use std::mem::MaybeUninit;

impl Code {
    pub(super) fn dense_seed<T: Symbol, const R: usize>(
        &self,
        input: &[T],
        block_id: usize,
        dst: &mut [MaybeUninit<[T; R]>],
    ) {
        let b = self.b;
        let m = self.roots.len();
        assert_eq!(dst.len(), m);
        assert_eq!(input.len(), self.k * R);
        assert!(block_id < self.k / b);
        let off = block_id * m * b;
        let coeff = &self.diagonal[off..off + m * b];
        fn seed<T: Symbol, const R: usize, const B: usize>(
            input: &[T],
            k: usize,
            offset: usize,
            rows: &[Weight],
            dst: &mut [MaybeUninit<[T; R]>],
        ) {
            let cols: [[T; R]; B] =
                std::array::from_fn(|j| std::array::from_fn(|i| input[i * k + offset + j]));
            // Every slot is filled before the outer encoder reads the chunk.
            assert_eq!(dst.len() * B, rows.len());
            for (z, row) in dst.iter_mut().zip(rows.chunks_exact(B)) {
                z.write(row_dot(&cols, row));
            }
        }
        match b {
            8 => seed::<T, R, 8>(input, self.k, block_id * b, coeff, dst),
            16 => seed::<T, R, 16>(input, self.k, block_id * b, coeff, dst),
            _ => panic!("dense seed requires b=8 or b=16"),
        }
    }

    // The caller has already applied the symmetric tensor of G gates.
    pub(super) fn dense_adj(&self, word: &[E], dst: &mut [E]) {
        let b = self.b;
        let m = self.roots.len();
        assert_eq!(word.len(), self.n);
        assert_eq!(dst.len(), self.k);
        assert_eq!(self.diagonal.len(), self.n * b);
        assert_eq!(self.k * m, self.n * b);
        dst.par_chunks_exact_mut(b)
            .zip(word.par_chunks_exact(m))
            .zip(self.diagonal.par_chunks_exact(m * b))
            .with_min_len(4)
            .for_each(|((out, x), coeff)| adj_block(out, x, coeff));
    }

    pub(super) fn dense_batch(&self, idx: &[usize], eta: &[E], s: &[E]) -> E {
        assert_eq!(idx.len(), eta.len());
        assert_eq!(s.len(), self.k.ilog2() as usize);
        if idx.is_empty() {
            return E::ZERO;
        }
        let m = self.roots.len();
        let b = self.b;
        assert!(matches!(b, 8 | 16));
        let l = (self.k / b).ilog2() as usize;
        let hi = crate::fold::eq(&s[..l]);
        let lo = crate::fold::eq(&s[l..]);
        if idx.len() == 1 {
            let j = idx[0];
            assert!(j < self.n);
            let mut total = E::ZERO;
            for (h, &x) in hi.iter().enumerate() {
                let off = (h * m + j % m) * b;
                let mut v = E::ZERO;
                for (&a, &w) in lo.iter().zip(&self.diagonal[off..off + b]) {
                    v += a * w.get();
                }
                let g = F(1u32 << ((j / m) & h).count_ones(), 0);
                total += x * (v * g);
            }
            return total * eta[0];
        }
        // Compute G^T S^T eta once. The seed adjoint then needs only
        // one b-element scratch block at a time. Keep verification serial.
        let mut v = vec![E::ZERO; self.n];
        for (&j, &x) in idx.iter().zip(eta) {
            v[j] += x;
        }
        super::diagonal::elements(&mut v, m);
        let mut total = E::ZERO;
        for ((x, coeff), &a) in v
            .chunks_exact(m)
            .zip(self.diagonal.chunks_exact(m * b))
            .zip(&hi)
        {
            let mut tmp = [E::ZERO; 16];
            adj_block(&mut tmp[..b], x, coeff);
            let mut z = E::ZERO;
            for (&u, &w) in tmp.iter().zip(&lo) {
                z += u * w;
            }
            total += a * z;
        }
        total
    }
}

#[cfg(any(test, not(all(target_arch = "x86_64", target_feature = "avx2"))))]
fn row_scalar<T: Symbol, const R: usize, const B: usize>(
    x: &[[T; R]; B],
    row: &[Weight],
) -> [T; R] {
    let mut z = x[0].map(|v| v * row[0].get());
    for (term, &w) in x[1..].iter().zip(&row[1..]) {
        let c = w.get();
        for (y, &a) in z.iter_mut().zip(term) {
            *y = *y + a * c;
        }
    }
    z
}

#[cfg(any(test, not(all(target_arch = "x86_64", target_feature = "avx2"))))]
fn adj_scalar(out: &mut [E], x: &[E], coeff: &[Weight]) {
    let b = out.len();
    for (&a, row) in x.iter().zip(coeff.chunks_exact(b)) {
        for (y, &w) in out.iter_mut().zip(row) {
            *y += a * w.get();
        }
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
use self::{adj_scalar as adj_block, row_scalar as row_dot};

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
use self::packed::{adj_block, row_dot};

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod packed {
    use super::*;
    use std::arch::x86_64::*;
    type V = __m256i;
    #[inline(always)]
    unsafe fn splat(x: u32) -> V {
        _mm256_set1_epi32(x as i32)
    }

    // Each pair contributes less than 2p² < pR where R=2^32. The sum
    // stays below 2pR<2^64, and subtracting pR changes only its high word.
    #[inline(always)]
    unsafe fn acc(z: V, a: V, b: V, c: V, d: V) -> V {
        let t = _mm256_add_epi64(
            z,
            _mm256_add_epi64(_mm256_mul_epu32(a, b), _mm256_mul_epu32(c, d)),
        );
        _mm256_min_epu32(t, _mm256_sub_epi64(t, _mm256_set1_epi64x((P as i64) << 32)))
    }
    #[inline(always)]
    unsafe fn finish(re: V, im: V) -> V {
        let p = splat(P);
        let inv = splat(2u32.wrapping_sub(P));
        let red = |x| _mm256_sub_epi64(x, _mm256_mul_epu32(_mm256_mul_epu32(x, inv), p));
        let z = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(re)), red(im));
        _mm256_min_epu32(z, _mm256_add_epi32(z, p))
    }
    #[inline]
    pub(super) fn row_dot<T: Symbol, const R: usize, const B: usize>(
        x: &[[T; R]; B],
        row: &[Weight],
    ) -> [T; R] {
        const {
            assert!(size_of::<[T; R]>() % 32 == 0 && P < 1 << 31);
        }
        assert_eq!(row.len(), B);
        // SAFETY: Symbol has only repr(C) F and E with no padding.
        // All loads stay in a row, stores cover the result exactly once.
        unsafe {
            let mut y = MaybeUninit::<[T; R]>::uninit();
            let count = size_of::<[T; R]>() / 32;
            for off in (0..count).step_by(4) {
                let len = (count - off).min(4);
                let mut re = [_mm256_setzero_si256(); 4];
                let mut im = re;
                for (term, w) in x.iter().zip(row) {
                    let a = splat(w.a);
                    let b = splat(w.b);
                    let d = splat(w.nb);
                    for i in 0..len {
                        let u = _mm256_loadu_si256(term.as_ptr().cast::<V>().add(off + i));
                        let v = _mm256_srli_epi64::<32>(u);
                        re[i] = acc(re[i], u, a, v, d);
                        im[i] = acc(im[i], v, a, u, b);
                    }
                }
                for i in 0..len {
                    _mm256_storeu_si256(
                        y.as_mut_ptr().cast::<V>().add(off + i),
                        finish(re[i], im[i]),
                    );
                }
            }
            y.assume_init()
        }
    }

    pub(super) fn adj_block(out: &mut [E], x: &[E], coeff: &[Weight]) {
        let b = out.len();
        assert!(b % 4 == 0 && coeff.len() == x.len() * b);
        // SAFETY: AVX2 is enabled. Four pairs of canonical limbs are
        // stored in a local [F;4] with no padding, never beyond the block.
        unsafe {
            for (t, chunk) in out.chunks_exact_mut(4).enumerate() {
                let mut re = [_mm256_setzero_si256(); 3];
                let mut im = re;
                for (&E(x0, x1, x2), row) in x.iter().zip(coeff.chunks_exact(b)) {
                    let row = &row[4 * t..4 * t + 4];
                    let gather = |f: fn(&Weight) -> u32| {
                        _mm256_setr_epi64x(
                            f(&row[0]) as i64,
                            f(&row[1]) as i64,
                            f(&row[2]) as i64,
                            f(&row[3]) as i64,
                        )
                    };
                    let a = gather(|w| w.a);
                    let b = gather(|w| w.b);
                    let d = gather(|w| w.nb);
                    for (i, F(u, v)) in [x0, x1, x2].into_iter().enumerate() {
                        let u = splat(u);
                        let v = splat(v);
                        re[i] = acc(re[i], u, a, v, d);
                        im[i] = acc(im[i], v, a, u, b);
                    }
                }
                let mut v = [[F::ZERO; 4]; 3];
                for i in 0..3 {
                    _mm256_storeu_si256(v[i].as_mut_ptr().cast(), finish(re[i], im[i]));
                }
                for (j, y) in chunk.iter_mut().enumerate() {
                    *y += E(v[0][j], v[1][j], v[2][j]);
                }
            }
        }
    }
}

#[test]
fn dense_multiply_vs_scalar() {
    let mut t = Tape::new(b"wide/dense/packed");
    let near = F(P - 1, P - 1);
    let mut coeff = (0..16 * 257)
        .map(|_| Weight::new(t.base()))
        .collect::<Vec<_>>();
    let mut x = t.vector(257);
    x[0] = E(near, near, near);
    coeff[0] = Weight::new(F::ZERO);
    coeff[1] = Weight::new(near);
    for extreme in [false, true] {
        if extreme {
            coeff.fill(Weight::new(near));
            x.fill(E(near, near, near));
        }
        let mut a = t.vector(16);
        let mut b = a.clone();
        adj_block(&mut a, &x, &coeff);
        adj_scalar(&mut b, &x, &coeff);
        assert_eq!(a, b);
        let cols: [[E; 8]; 16] = std::array::from_fn(|j| std::array::from_fn(|i| x[8 * j + i]));
        let f: [[F; 32]; 8] = std::array::from_fn(|j| std::array::from_fn(|i| x[32 * j + i].0));
        assert_eq!(
            row_dot(&cols, &coeff[..16]),
            row_scalar(&cols, &coeff[..16])
        );
        assert_eq!(row_dot(&f, &coeff[..8]), row_scalar(&f, &coeff[..8]));
    }
}
