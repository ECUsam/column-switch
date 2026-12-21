//! Systematic Cauchy for b != 16.  At b=16 two reciprocal lifts
//! replace one large dense product by four short products and four scaled-add gates.
//! Rows are in groups of four. They need not contain unit vectors.
use super::*;

#[derive(Clone, Copy)]
struct Plan {
    g: [[u32; 4]; 4],
    taps: [u32; 4],
}

fn inverse(x: F) -> F {
    assert!(x.1 == 0 && x.0 != 0);
    x.pow((P - 2) as u64)
}
fn orbit(i: usize) -> [F; 6] {
    let x = F::from_u32((i + 2) as u32);
    let two = F(2, 0);
    let y = -(two * x + F::ONE) * inverse(x + two);
    let a = inverse(x);
    let b = inverse(y);
    let u = (two * (x + a) + F(5, 0)) * inverse(F(3, 0));
    let v = (two * (y + b) + F(5, 0)) * inverse(F(3, 0));
    assert_eq!(u * v, F::ONE);
    assert!(u != v && x != a && y != b);
    [u, v, x, a, b, y]
}

// The first-layer outputs are ordered by v, u. Put d0 = 1/x-x,
// d1 = y-1/y. Then d1 = d0/u, so d0(1+v)=d1(1+u).
// We can propagate both pair differences by addition. Folding these
// factors into the four short products eliminates separate scaling of
// the branches. Dividing by the corresponding factors at the four
// poles changes only the message basis and leaves all short identity
// rows free of multiplications.
fn factors(p: [F; 6]) -> [F; 4] {
    let [u, v, x, a, b, y] = p;
    let d0 = a - x;
    let d1 = y - b;
    assert_eq!(d0 * (F::ONE + v), d1 * (F::ONE + u));
    [F::ONE, u - v, d1 - d0, d0 * (F::ONE + v)]
}

pub(super) struct Matrix {
    coeff: Vec<F>,
    mont: Vec<u32>,
    lifts: Vec<Plan>,
}
impl Matrix {
    pub(super) fn lifted(m: usize) -> Self {
        // t = u + 1/u,  u = (2*(x + 1/x)+5)/3.  Each lift T
        // has T(x)-T(r) = a*(x-r)*(x-1/r)/x, a != 0.
        // At a non-systematic row, divide by x and multiply by a.
        // Every pair (1,x)/((x-r)(x-1/r)) becomes two Cauchy
        // columns by an invertible change of basis. The evaluations at
        // the two poles are precisely the corresponding residues up to
        // nonzero scalars. The same row scalings act on both halves.
        let points: Vec<_> = (0..m / 4).map(orbit).collect();
        let t: Vec<_> = points.iter().map(|q| q[0] + q[1]).collect();
        let mut check: Vec<_> = t.iter().map(|f| f.0).collect();
        check.sort_unstable();
        assert!(check.windows(2).all(|w| w[0] != w[1]));
        let mut coeff = Vec::with_capacity(m * 16);
        let mut lifts = Vec::with_capacity(m / 4);
        let mont = |v| Weight::new(v).a;
        let den: [[F; 4]; 4] = std::array::from_fn(|j| factors(points[j]).map(inverse));
        for (i, &p) in points.iter().enumerate() {
            let g: [F; 4] = std::array::from_fn(|j| {
                if i < 4 {
                    F((i == j) as u32, 0)
                } else {
                    inverse(t[i] - t[j])
                }
            });
            let q = factors(p);
            let [_, v, x, a, h, y] = p;
            let taps = [
                v * inverse(q[1]),
                (a - x) * inverse(q[2]),
                x * inverse(a - x),
                h * inverse(y - h),
            ];
            let short =
                std::array::from_fn(|s| std::array::from_fn(|j| mont(g[j] * q[s] * den[j][s])));
            lifts.push(Plan {
                g: short,
                taps: taps.map(mont),
            });
            // For point r let u=T(r), w=1/u. The unscaled coefficients
            // [1,w,r,r(1+w)] give the same column span as [1,w,r,r*w].
            // Multiplying the whole row by u and swapping columns
            // recovers the two original reciprocal lifts [1,u,r,r*u].
            for r in 0..4 {
                let w = p[1 - (r >> 1)];
                let z = p[2 + r];
                for (s, h) in [F::ONE, w, z, z * (F::ONE + w)].into_iter().enumerate() {
                    for j in 0..4 {
                        coeff.push(g[j] * h * den[j][s]);
                    }
                }
            }
        }
        Self {
            coeff,
            mont: Vec::new(),
            lifts,
        }
    }
    pub(super) fn new(m: usize, b: usize) -> Self {
        assert!(matches!(b, 4 | 8 | 16 | 32) && m >= b && m < P as usize);
        if b == 16 {
            assert_eq!(m % 4, 0);
            // Use lifted() only when the protocol selects a reciprocal seed.
        }
        let inv: Vec<_> = (1..=m)
            .map(|j| F(j as u32, 0).pow((P - 2) as u64))
            .collect();
        let coeff = (0..m * b)
            .map(|pos| {
                let (i, j) = (pos / b, pos % b);
                if i < b {
                    F((i == j) as u32, 0)
                } else {
                    inv[i - b + j]
                }
            })
            .collect::<Vec<_>>();
        let mont = coeff.iter().map(|&x| Weight::new(x).a).collect();
        Self {
            coeff,
            mont,
            lifts: Vec::new(),
        }
    }
    #[inline]
    pub(super) fn row(&self, j: usize, b: usize) -> &[F] {
        &self.coeff[j * b..(j + 1) * b]
    }
    pub(super) fn bytes(&self) -> usize {
        self.coeff.len() * 8 + self.mont.len() * 4 + self.lifts.len() * size_of::<Plan>()
    }
    pub(super) fn seed<T: Symbol, const R: usize>(
        &self,
        b: usize,
        input: &[T],
        k: usize,
        start: usize,
        dst: &mut [std::mem::MaybeUninit<[T; R]>],
    ) {
        if !self.lifts.is_empty() {
            assert_eq!(b, 16);
            assert_eq!(dst.len(), 4 * self.lifts.len());
            let x: [[T; R]; 16] =
                std::array::from_fn(|i| std::array::from_fn(|r| input[r * k + start + i]));
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            fast_seed(&x, &self.lifts, dst);
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            for (i, (group, p)) in dst.chunks_exact_mut(4).zip(&self.lifts).enumerate() {
                let mut v = [[x[0][0]; R]; 4];
                for j in 0..4 {
                    v[j] = if i < 4 {
                        x[4 * j + i]
                    } else {
                        scalar(&x[4 * j..4 * j + 4], &p.g[j])
                    };
                }
                let [u, t, k, l] = p.taps.map(|a| Weight { a, b: 0, nb: 0 }.get());
                let a: [T; R] = std::array::from_fn(|i| v[0][i] + v[1][i] * u);
                let c: [T; R] = std::array::from_fn(|i| v[3][i] + v[2][i] * t);
                let d: [T; R] = std::array::from_fn(|i| c[i] + v[2][i]);
                let out0: [T; R] = std::array::from_fn(|i| a[i] + c[i] * k);
                let out2: [T; R] = std::array::from_fn(|i| a[i] + v[1][i] + d[i] * l);
                group[0].write(out0);
                group[1].write(std::array::from_fn(|i| out0[i] + c[i]));
                group[2].write(out2);
                group[3].write(std::array::from_fn(|i| out2[i] + d[i]));
            }
            return;
        }
        for (i, y) in dst[..b].iter_mut().enumerate() {
            y.write(std::array::from_fn(|r| input[r * k + start + i]));
        }
        let (src, tail) = dst.split_at_mut(b);
        // SAFETY: the b disjoint seed columns have just been filled.
        let src = unsafe { std::slice::from_raw_parts(src.as_ptr().cast::<[T; R]>(), b) };
        for (out, g) in tail.iter_mut().zip(self.mont[b * b..].chunks_exact(b)) {
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            out.write(mdot(src, g));
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            out.write(scalar(src, g));
        }
    }
}
#[cfg(any(test, not(all(target_arch = "x86_64", target_feature = "avx2"))))]
fn scalar<T: Symbol, const R: usize>(x: &[[T; R]], g: &[u32]) -> [T; R] {
    let c = |m| Weight { a: m, b: 0, nb: 0 }.get();
    let mut y = x[0].map(|v| v * c(g[0]));
    for (v, &a) in x[1..].iter().zip(&g[1..]) {
        let z = c(a);
        for j in 0..R {
            y[j] = y[j] + v[j] * z
        }
    }
    y
}
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
fn mdot<T: Symbol, const R: usize>(x: &[[T; R]], g: &[u32]) -> [T; R] {
    use std::arch::x86_64::*;
    const {
        assert!(size_of::<[T; R]>() % 32 == 0 && size_of::<[T; R]>() <= 256 && P < (1 << 31));
    }
    debug_assert_eq!(x.len(), g.len());
    // Products are < p^2. Two products contribute < p*2^32. Subtract
    // p*2^32 once per pair, then reduce the whole column only once.
    // SAFETY: Symbol is private and implemented only for the two packed repr(C)
    // field types. All lanes use canonical limbs and writes cover one array.
    unsafe {
        let lim = _mm256_set1_epi64x((P as i64) << 32);
        let p = _mm256_set1_epi32(P as i32);
        let inv = _mm256_set1_epi32(2u32.wrapping_sub(P) as i32);
        let mut out = std::mem::MaybeUninit::<[T; R]>::uninit();
        let count = size_of::<[T; R]>() / 32;
        for off in (0..count).step_by(4) {
            let mut a = [_mm256_setzero_si256(); 4];
            let mut b = a;
            for (pair, c) in x.chunks_exact(2).zip(g.chunks_exact(2)) {
                let one = _mm256_set1_epi32(c[0] as i32);
                let two = _mm256_set1_epi32(c[1] as i32);
                let plus = |v, y, z| {
                    let t = _mm256_add_epi64(
                        v,
                        _mm256_add_epi64(_mm256_mul_epu32(y, one), _mm256_mul_epu32(z, two)),
                    );
                    _mm256_min_epu32(t, _mm256_sub_epi64(t, lim))
                };
                for j in 0..(count - off).min(4) {
                    let u = _mm256_loadu_si256(pair[0].as_ptr().cast::<__m256i>().add(off + j));
                    let v = _mm256_loadu_si256(pair[1].as_ptr().cast::<__m256i>().add(off + j));
                    a[j] = plus(a[j], u, v);
                    b[j] = plus(b[j], _mm256_srli_epi64::<32>(u), _mm256_srli_epi64::<32>(v));
                }
            }
            let red = |v| _mm256_sub_epi64(v, _mm256_mul_epu32(_mm256_mul_epu32(v, inv), p));
            for j in 0..(count - off).min(4) {
                let t = _mm256_blend_epi32::<0xaa>(_mm256_srli_epi64::<32>(red(a[j])), red(b[j]));
                _mm256_storeu_si256(
                    out.as_mut_ptr().cast::<__m256i>().add(off + j),
                    _mm256_min_epu32(t, _mm256_add_epi32(t, p)),
                );
            }
        }
        out.assume_init()
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
fn fast_seed<T: Symbol, const R: usize>(
    x: &[[T; R]; 16],
    plans: &[Plan],
    dst: &mut [std::mem::MaybeUninit<[T; R]>],
) {
    use std::arch::x86_64::*;
    const {
        assert!(size_of::<[T; R]>() % 32 == 0 && P < (1 << 31));
    }
    assert_eq!(dst.len(), plans.len() * 4);
    // SAFETY: The private trait only admits contiguous repr(C) F/E
    // arrays. Each 32-byte strip is in bounds and written exactly once.
    // Four products of canonical 31-bit coefficients fit u64 and
    // sum to <2pR, R=2^32. Subtract pR once before Montgomery REDC.
    unsafe {
        let p = _mm256_set1_epi32(P as i32);
        let lim = _mm256_set1_epi64x((P as i64) << 32);
        let inv = _mm256_set1_epi32(2u32.wrapping_sub(P) as i32);
        let splat = |x: u32| _mm256_set1_epi32(x as i32);
        let odd = |x| _mm256_srli_epi64::<32>(x);
        let red = |v| _mm256_sub_epi64(v, _mm256_mul_epu32(_mm256_mul_epu32(v, inv), p));
        let pack = |a, b| {
            let z = _mm256_blend_epi32::<0xaa>(odd(red(a)), red(b));
            _mm256_min_epu32(z, _mm256_add_epi32(z, p))
        };
        let madd = |a, b, c| {
            let t = splat(c);
            let z = pack(_mm256_mul_epu32(b, t), _mm256_mul_epu32(odd(b), t));
            let v = _mm256_add_epi32(a, z);
            _mm256_min_epu32(v, _mm256_sub_epi32(v, p))
        };
        for (i, (group, plan)) in dst.chunks_exact_mut(4).zip(plans).enumerate() {
            let [u, v, k, l] = plan.taps;
            let add = |a, b| {
                let t = _mm256_add_epi32(a, b);
                _mm256_min_epu32(t, _mm256_sub_epi32(t, p))
            };
            for j in 0..size_of::<[T; R]>() / 32 {
                let load =
                    |idx: usize| _mm256_loadu_si256(x[idx].as_ptr().cast::<__m256i>().add(j));
                let dot = |off: usize| {
                    if i < 4 {
                        return load(off + i);
                    }
                    let [s, t, a, b] = plan.g[off / 4].map(splat);
                    let sum = |l, r, h, k| {
                        let e = _mm256_add_epi64(_mm256_mul_epu32(l, s), _mm256_mul_epu32(r, t));
                        let f = _mm256_add_epi64(_mm256_mul_epu32(h, a), _mm256_mul_epu32(k, b));
                        let z = _mm256_add_epi64(e, f);
                        _mm256_min_epu32(z, _mm256_sub_epi64(z, lim))
                    };
                    let (l, r, h, k) = (load(off), load(off + 1), load(off + 2), load(off + 3));
                    pack(sum(l, r, h, k), sum(odd(l), odd(r), odd(h), odd(k)))
                };
                let a = dot(0);
                let b = dot(4);
                let ab = madd(a, b, u);
                let ba = add(ab, b);
                let c = dot(8);
                let d = dot(12);
                let cd = madd(d, c, v);
                let dc = add(cd, c);
                let out0 = madd(ab, cd, k);
                let out2 = madd(ba, dc, l);
                let out = [out0, add(out0, cd), out2, add(out2, dc)];
                for (dst, value) in group.iter_mut().zip(out) {
                    _mm256_storeu_si256(dst.as_mut_ptr().cast::<__m256i>().add(j), value);
                }
            }
        }
    }
}

impl Code {
    pub(super) fn base_eval(&self, j: usize, p: &[E]) -> E {
        self.matrix
            .as_ref()
            .unwrap()
            .row(j & (self.roots.len() - 1), self.b)
            .iter()
            .zip(p)
            .fold(E::ZERO, |x, (&a, &b)| x + b * a)
    }
    pub(super) fn base_adj(&self, word: &[E], out: &mut [E]) {
        let m = self.matrix.as_ref().unwrap();
        for (j, &y) in word.iter().enumerate() {
            if y != E::ZERO {
                for (x, &a) in out.iter_mut().zip(m.row(j, self.b)) {
                    *x += y * a
                }
            }
        }
    }
}
#[test]
fn direct_check() {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let mut t = Tape::new(b"Cauchy-edges");
    for b in [4, 8, 32] {
        let mat = Matrix::new(8 * b, b);
        for j in b..8 * b {
            for (i, &x) in mat.row(j, b).iter().enumerate() {
                assert_eq!(x * F((j - b + i + 1) as u32, 0), F::ONE)
            }
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        {
            let q = F(P - 1, P - 1);
            let cols: Vec<[F; 32]> = (0..b).map(|_| std::array::from_fn(|_| t.base())).collect();
            let tail: Vec<[E; 8]> = (0..b).map(|_| std::array::from_fn(|_| t.ext())).collect();
            for row in mat.mont.chunks_exact(b) {
                assert_eq!(mdot(&cols, row), scalar(&cols, row));
                assert_eq!(mdot(&tail, row), scalar(&tail, row))
            }
            let a = vec![[q; 32]; b];
            let g = vec![P - 1; b];
            assert_eq!(mdot(&a, &g), scalar(&a, &g));
        }
    }
}

#[test]
fn reciprocal_seed_matches_matrix() {
    fn check<T: Symbol + std::fmt::Debug + PartialEq, const R: usize>(m: &Matrix, x: &[T]) {
        let mut out = vec![std::mem::MaybeUninit::<[T; R]>::uninit(); m.coeff.len() / 16];
        m.seed(16, x, 16, 0, &mut out);
        for (i, w) in out.into_iter().enumerate() {
            // SAFETY: seed fills all rows.
            let w = unsafe { w.assume_init() };
            let g = m.row(i, 16);
            for l in 0..R {
                let mut v = x[l * 16] * g[0];
                for j in 1..16 {
                    v = v + x[l * 16 + j] * g[j];
                }
                assert_eq!(w[l], v);
            }
        }
    }
    let mut t = Tape::new(b"two reciprocal lifts");
    for n in [64, 256, 512, 1024] {
        let mat = Matrix::lifted(n);
        check::<F, 32>(&mat, &(0..512).map(|_| t.base()).collect::<Vec<_>>());
        check::<E, 8>(&mat, &(0..128).map(|_| t.ext()).collect::<Vec<_>>());
        check::<F, 32>(&mat, &[F(P - 1, P - 1); 512]);
        // Normalize the first 16 rows to identity. The remaining matrix
        // must be a Cauchy matrix up to independent row and column scalings.
        let mut a = mat.coeff.clone();
        for j in 0..16 {
            let r = (j..16).find(|&i| a[j * 16 + i] != F::ZERO).unwrap();
            for k in 0..n {
                a.swap(k * 16 + r, k * 16 + j);
            }
            let z = inverse(a[16 * j + j]);
            for i in 0..n {
                a[16 * i + j] = a[16 * i + j] * z;
            }
            for col in 0..16 {
                if col == j {
                    continue;
                }
                let v = a[16 * j + col];
                for i in 0..n {
                    let tmp = a[16 * i + j] * v;
                    a[16 * i + col] -= tmp;
                }
            }
        }
        let pts: Vec<_> = (0..n).map(|i| orbit(i / 4)[2 + (i % 4)]).collect();
        let e = |i: usize, j: usize| a[16 * i + j] * (pts[i] - pts[j]);
        for i in 16..n {
            for j in 0..16 {
                assert_ne!(e(i, j), F::ZERO);
                assert_eq!(e(i, j) * e(16, 0), e(i, 0) * e(16, j));
            }
        }
    }
}
