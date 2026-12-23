//! Prime-field P1 tail. Each of the 96 multiplier rows contains 227
//! independently sampled coefficients in ascending degree order.
//! A row packs coefficients i = u + 32*v. The logical vector has v fastest.
use crate::field::{E, F, P};
use rayon::prelude::*;

const K: usize = 1024;
const N: usize = 16384;
const W: usize = 96;
const MU: usize = 32;
const TILE: usize = 256;
pub(crate) const ZLEN: usize = 227;
const G1: usize = K + ZLEN - 1;
const G2: usize = K + 5 * MU;

#[inline(always)]
fn add(a: u32, b: u32) -> u32 {
    let c = a + b;
    c.min(c.wrapping_sub(P))
}
#[inline(always)]
fn sub(a: u32, b: u32) -> u32 {
    let c = a.wrapping_sub(b);
    c.min(c.wrapping_add(P))
}
#[inline(always)]
fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P as u64) as u32
}
fn pow(a: u32, n: usize) -> u32 {
    F(a, 0).pow(n as u64).0
}
fn root(n: usize) -> u32 {
    pow(F::GEN, (P as usize - 1) / n)
}
fn limbs(E(F(a, b), F(c, d), F(e, f)): E) -> [u32; 6] {
    [a, b, c, d, e, f]
}

pub(crate) fn coefficients(x: &[E]) -> Vec<u32> {
    assert_eq!(x.len(), 16 * K);
    let mut f = vec![0; W * K];
    for (a, block) in x.chunks_exact(K).enumerate() {
        for (j, &val) in block.iter().enumerate() {
            let exponent = j / MU + MU * (j % MU);
            for (b, c) in limbs(val).into_iter().enumerate() {
                f[(6 * a + b) * K + exponent] = c;
            }
        }
    }
    f
}

// Shoup multiplication. The approximate quotient misses by at most one,
// hence the unreduced result fits in u32 for both primes.
#[derive(Clone, Copy)]
struct Tw(u32, u32);
impl Tw {
    fn new(w: u32) -> Self {
        Self(w, (((w as u64) << 32) / P as u64) as u32)
    }
    #[inline(always)]
    fn times(self, y: u32) -> u32 {
        let q = ((y as u64 * self.1 as u64) >> 32) as u32;
        let r = y.wrapping_mul(self.0).wrapping_sub(q.wrapping_mul(P));
        r.min(r.wrapping_sub(P))
    }
}
fn roots(n: usize, inverse: bool) -> Vec<Tw> {
    let mut t = vec![Tw::new(1); n];
    let mut w = root(n);
    if inverse {
        w = pow(w, P as usize - 2);
    }
    let mut m = n / 2;
    while m > 0 {
        let mut r = 1;
        for v in &mut t[m..2 * m] {
            *v = Tw::new(r);
            r = mul(r, w);
        }
        w = mul(w, w);
        m /= 2;
    }
    t
}

type Col = [u32; W];
fn butterfly(a: &mut [Col], b: &mut [Col], tw: &[Tw]) {
    for ((x, y), &w) in a.iter_mut().zip(b).zip(tw) {
        for i in 0..W {
            let u = x[i];
            let v = w.times(y[i]);
            x[i] = add(u, v);
            y[i] = sub(u, v);
        }
    }
}
fn encode_into(f: &[u32], table: &mut [Col]) {
    assert_eq!((f.len(), table.len()), (W * K, N));
    const FACTOR: usize = N / K;
    let tw = roots(N, false);
    table
        .par_chunks_mut(TILE)
        .enumerate()
        .for_each(|(tile, cols)| {
            // The first log2(FACTOR) stages merely replicate each coefficient.
            for (i, dst) in cols.chunks_exact_mut(FACTOR).enumerate() {
                let j = (tile * (TILE / FACTOR) + i).reverse_bits() >> (usize::BITS - K.ilog2());
                dst.fill(std::array::from_fn(|r| f[r * K + j]));
            }
            let mut m = FACTOR;
            while m < TILE {
                for ab in cols.chunks_exact_mut(2 * m) {
                    let (a, b) = ab.split_at_mut(m);
                    butterfly(a, b, &tw[m..2 * m]);
                }
                m *= 2;
            }
        });
    let mut m = TILE;
    while m < N {
        table.par_chunks_mut(2 * m).for_each(|ab| {
            let (a, b) = ab.split_at_mut(m);
            a.par_chunks_mut(TILE)
                .zip(b.par_chunks_mut(TILE))
                .zip(tw[m..2 * m].par_chunks(TILE))
                .for_each(|((l, r), t)| butterfly(l, r, t));
        });
        m *= 2;
    }
}

// Keep the byte allocation and its original deallocation layout. Only the
// exclusive borrow is reinterpreted, and only for the duration of the NTT.
#[cfg(all(target_endian = "little", any(test, not(feature = "copy-tail"))))]
fn encode_in_place(f: &[u32], bytes: &mut [u8]) -> bool {
    const {
        assert!(size_of::<Col>() == W * 4);
    }
    // SAFETY: bytes are initialized, all bit patterns are valid for an array
    // of u32, and neither type has padding. align_to_mut proves alignment and
    // produces disjoint regions. Do not retain a view after this borrow.
    let (prefix, cols, suffix) = unsafe { bytes.align_to_mut::<Col>() };
    if !prefix.is_empty() || !suffix.is_empty() || cols.len() != N {
        return false;
    }
    encode_into(f, cols);
    true
}

fn encode_copy(f: &[u32], bytes: &mut [u8]) {
    let mut table = vec![[0; W]; N];
    encode_into(f, &mut table);
    bytes
        .par_chunks_mut(4 * W * TILE)
        .zip(table.par_chunks(TILE))
        .for_each(|(dst, cols)| {
            for (b, &v) in dst.chunks_exact_mut(4).zip(cols.iter().flatten()) {
                b.copy_from_slice(&v.to_le_bytes());
            }
        });
}

pub(crate) fn encode(f: &[u32]) -> Vec<u8> {
    let mut bytes = vec![0u8; N * 4 * W];
    #[cfg(all(target_endian = "little", not(feature = "copy-tail")))]
    if encode_in_place(f, &mut bytes) {
        return bytes;
    }
    // Big-endian, a byte allocation without u32 alignment, or ablation.
    encode_copy(f, &mut bytes);
    bytes
}

// All products fit into a length-2048 transform. Sum the spectra before
// interpolation, so only one inverse transform is needed.
const C: usize = 2048;
fn transform(v: &[u32], tw: &[Tw]) -> Vec<u32> {
    let size = v.len().next_power_of_two();
    let mut out = vec![0; C];
    for (i, chunk) in out.chunks_exact_mut(C / size).enumerate() {
        let j = i.reverse_bits() >> (usize::BITS - size.ilog2());
        chunk.fill(v.get(j).copied().unwrap_or(0));
    }
    let mut m = C / size;
    while m < C {
        for ab in out.chunks_exact_mut(2 * m) {
            let (a, b) = ab.split_at_mut(m);
            for ((x, y), &w) in a.iter_mut().zip(b).zip(&tw[m..2 * m]) {
                let u = *x;
                let v = w.times(*y);
                *x = add(u, v);
                *y = sub(u, v);
            }
        }
        m *= 2;
    }
    out
}
pub(crate) fn first(f: &[u32], z: &[u32]) -> Vec<u32> {
    assert_eq!((f.len(), z.len()), (W * K, W * ZLEN));
    let tw = roots(C, false);
    let spectrum = f
        .par_chunks_exact(K)
        .zip(z.par_chunks_exact(ZLEN))
        .map(|(row, zr)| {
            let mut a = transform(row, &tw);
            let b = transform(zr, &tw);
            for (x, y) in a.iter_mut().zip(b) {
                *x = mul(*x, y);
            }
            a
        })
        .reduce_with(|mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x = add(*x, y);
            }
            a
        })
        .unwrap();
    let mut g = transform(&spectrum, &roots(C, true));
    let scale = pow(C as u32, P as usize - 2);
    g.truncate(G1);
    for x in &mut g {
        *x = mul(*x, scale);
    }
    g
}

fn eq_weights(t: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; 1 << t.len()];
    out[0] = E::ONE;
    for (b, &r) in t.iter().enumerate() {
        for i in (0..1 << b).rev() {
            let x = out[i];
            let y = x * r;
            out[2 * i] = x - y;
            out[2 * i + 1] = y;
        }
    }
    out
}

// Invert the matrix whose columns are the six powers of zeta written in
// the tower basis. Rank six is equivalent to B(zeta) = E.
pub(crate) fn weights(t: &[E], zeta: E) -> Option<Vec<u32>> {
    if t.len() != 9 {
        return None;
    }
    let mut mat = [[0u32; 12]; 6];
    let mut power = E::ONE;
    for j in 0..6 {
        for (i, x) in limbs(power).into_iter().enumerate() {
            mat[i][j] = x;
        }
        mat[j][j + 6] = 1;
        power *= zeta;
    }
    for j in 0..6 {
        let p = (j..6).find(|&i| mat[i][j] != 0)?;
        mat.swap(p, j);
        let inv = pow(mat[j][j], P as usize - 2);
        for x in &mut mat[j] {
            *x = mul(*x, inv);
        }
        let pivot = mat[j];
        for (i, row) in mat.iter_mut().enumerate() {
            if i != j {
                let c = row[j];
                for (x, &y) in row.iter_mut().zip(&pivot) {
                    *x = sub(*x, mul(c, y));
                }
            }
        }
    }
    let basis = [
        E::ONE,
        E::from(F(0, 1)),
        E(F::ZERO, F::ONE, F::ZERO),
        E(F::ZERO, F(0, 1), F::ZERO),
        E(F::ZERO, F::ZERO, F::ONE),
        E(F::ZERO, F::ZERO, F(0, 1)),
    ];
    let mut l = Vec::with_capacity(W * 6);
    for lambda in eq_weights(&t[..4]) {
        for b in basis {
            let y = limbs(lambda * b);
            for row in &mat {
                l.push(
                    row[6..]
                        .iter()
                        .zip(&y)
                        .fold(0, |sum, (&u, &v)| add(sum, mul(u, v))),
                );
            }
        }
    }
    Some(l)
}

pub(crate) fn second(f: &[u32], l: &[u32]) -> Vec<u32> {
    assert_eq!((f.len(), l.len()), (W * K, W * 6));
    let mut out = vec![0u32; G2];
    for (row, lr) in f.chunks_exact(K).zip(l.chunks_exact(6)) {
        for (j, &c) in lr.iter().enumerate() {
            let w = Tw::new(c);
            for (u, &x) in out[j * MU..][..K].iter_mut().zip(row) {
                *u = add(*u, w.times(x));
            }
        }
    }
    out
}

pub(crate) fn linkage(h: &[E], g2: &[u32], t: &[E], zeta: E) -> bool {
    if h.len() != MU || g2.len() != G2 || t.len() != 9 || g2.iter().any(|&x| x >= P) {
        return false;
    }
    let lhs = h.iter().rev().fold(E::ZERO, |s, &x| s * zeta + x);
    let theta = eq_weights(&t[4..]);
    let rhs = if cfg!(feature = "legacy-aux") {
        let rhs = g2.chunks_exact(MU).rev().fold(E::ZERO, |s, row| {
            let y = row
                .iter()
                .zip(&theta)
                .fold(E::ZERO, |v, (&x, &w)| v + w * F(x, 0));
            s * zeta + y
        });
        rhs
    } else {
        let prepared = crate::short_products::BaseWeights::new(&theta);
        g2.chunks_exact(MU).rev().fold(E::ZERO, |s, row| {
            s * zeta + prepared.apply(row.try_into().unwrap())
        })
    };
    lhs == rhs
}

// Reuse x^i across all 96 rows. Four 31-bit products fit in u64.
// A block contains at most ZLEN products, so its upper bits above
// bit 61 contribute at most ZLEN * P after folding by 2^62 mod P.
#[cfg(test)]
fn dot(row: &[u32], powers: &[u32; ZLEN]) -> u32 {
    const R: u64 = (1u64 << 62) % P as u64;
    debug_assert!(row.len() <= ZLEN);
    let mut sum = 0u128;
    let split = row.len() & !3;
    for (a, b) in row[..split].chunks_exact(4).zip(powers.chunks_exact(4)) {
        let group = a[0] as u64 * b[0] as u64
            + a[1] as u64 * b[1] as u64
            + a[2] as u64 * b[2] as u64
            + a[3] as u64 * b[3] as u64;
        sum += group as u128;
    }
    for (&a, &b) in row[split..].iter().zip(&powers[split..]) {
        sum += (a as u64 * b as u64) as u128;
    }
    let folded = (sum as u64 & ((1u64 << 62) - 1)) + (sum >> 62) as u64 * R;
    (folded % P as u64) as u32
}
#[cfg(test)]
pub(crate) fn column(j: usize, leaf: &[u8], z: &[u32], g1: &[u32], l: &[u32], g2: &[u32]) -> bool {
    if j >= N
        || leaf.len() != 4 * W
        || z.len() != W * ZLEN
        || g1.len() != G1
        || l.len() != W * 6
        || g2.len() != G2
        || g1.iter().chain(g2).any(|&x| x >= P)
    {
        return false;
    }
    let x = pow(root(N), j);
    let mut powers = [1u32; ZLEN];
    for i in 1..ZLEN {
        powers[i] = mul(powers[i - 1], x);
    }
    let step = mul(powers[ZLEN - 1], x);
    let eval = |row: &[u32]| {
        row.chunks(ZLEN)
            .rev()
            .fold(0, |s, chunk| add(mul(s, step), dot(chunk, &powers)))
    };
    let mut a = 0;
    let mut b = 0;
    for ((bytes, zr), lr) in leaf
        .chunks_exact(4)
        .zip(z.chunks_exact(ZLEN))
        .zip(l.chunks_exact(6))
    {
        let v = u32::from_le_bytes(bytes.try_into().unwrap());
        if v >= P {
            return false;
        }
        a = add(a, mul(v, dot(zr, &powers)));
        let y = lr
            .iter()
            .enumerate()
            .fold(0, |s, (i, &c)| add(s, mul(c, powers[i * MU])));
        b = add(b, mul(v, y));
    }
    a == eval(g1) && b == eval(g2)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn challenges() -> Vec<E> {
        (0..9)
            .map(|i| E(F(3, i + 1), F(11 * i, 17), F(i, 31)))
            .collect()
    }

    #[test]
    fn block_dot_at_bounds() {
        let ones = [P - 1; ZLEN];
        for len in 0..=ZLEN {
            assert_eq!(dot(&ones[..len], &ones), len as u32);
        }
    }

    #[cfg(target_endian = "little")]
    #[test]
    fn aligned_bytes_match_copy_and_misalignment_falls_back() {
        let len = N * W * 4;
        let mut raw = vec![0u8; len + 4];
        let offset = raw.as_ptr().align_offset(align_of::<Col>());
        assert!(offset < 4);
        let f: Vec<_> = (0..W * K)
            .map(|i| (i as u32).wrapping_mul(521_821) % P)
            .collect();
        let bad = offset + 1;
        if align_of::<Col>() > 1 {
            assert!(!encode_in_place(&f, &mut raw[bad..bad + len]));
            assert!(raw.iter().all(|&x| x == 0));
        }
        let dst = &mut raw[offset..offset + len];
        assert!(encode_in_place(&f, dst));
        let mut copied = vec![0u8; len];
        encode_copy(&f, &mut copied);
        assert_eq!(dst.len(), copied.len());
        assert!(dst == copied.as_slice());
    }

    #[test]
    fn basis_and_degree() {
        let t = challenges();
        assert!(weights(&t, E::ONE).is_none());
        assert!(weights(&t, E::from(F(0, 1))).is_none());
        let zeta = E(F(2, 3), F(5, 7), F(11, 13));
        let l = weights(&t, zeta).unwrap();
        assert_eq!(l.len(), 6 * W);
        for (i, lr) in l.chunks_exact(6).enumerate() {
            let mut bytes = [0u8; E::SIZE];
            bytes[4 * (i % 6)] = 1;
            let mut want = E::take(&mut bytes.as_slice()).unwrap();
            for (bit, &r) in t[..4].iter().rev().enumerate() {
                want *= if (i / 6) >> bit & 1 == 1 {
                    r
                } else {
                    E::ONE - r
                };
            }
            let got = lr
                .iter()
                .rev()
                .fold(E::ZERO, |s, &c| s * zeta + E::from_u32(c));
            assert_eq!(got, want);
        }
    }

    #[test]
    fn direct_folds_and_column_equations() {
        let mut seed = 42u64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as u32 % P
        };
        let mut h: Vec<E> = (0..16 * K)
            .map(|_| E(F(next(), next()), F(next(), next()), F(next(), next())))
            .collect();
        let f = coefficients(&h);
        let table = encode(&f);
        let z: Vec<_> = (0..W * ZLEN).map(|_| next()).collect();
        let t = challenges();
        let zeta = E(F(2, 3), F(5, 7), F(11, 13));
        let l = weights(&t, zeta).unwrap();
        let g1 = first(&f, &z);
        let g2 = second(&f, &l);
        assert_eq!((z.len(), g1.len(), g2.len()), (96 * 227, 1250, 1184));
        // Verify the batched path on the actual row-major random multipliers
        // and both honest polynomial products, including the partial SIMD row.
        let ids: Vec<usize> = (0..34).map(|j| (j * 557 + N - 1) % N).collect();
        let leaves: Vec<_> = ids.iter().map(|&j| &table[4 * W * j..][..4 * W]).collect();
        assert!(crate::fastcheck::columns(
            &ids, &leaves, &z, &g1, &l, &g2, N
        ));
        for j in [224, 225, 226] {
            let mut changed = z.clone();
            let i = (W - 1) * ZLEN + j;
            changed[i] = add(changed[i], 1);
            assert!(!crate::fastcheck::columns(
                &ids, &leaves, &changed, &g1, &l, &g2, N
            ));
        }
        for &r in &t {
            let half = h.len() / 2;
            for j in 0..half {
                h[j] = h[j] * (E::ONE - r) + h[j + half] * r;
            }
            h.truncate(half);
        }
        assert!(linkage(&h, &g2, &t, zeta));
        h[0] += E::ONE;
        assert!(!linkage(&h, &g2, &t, zeta));
        for j in [0, 1, 17, 1024, 9385, N - 1] {
            let leaf = &table[4 * W * j..][..4 * W];
            let x = F(F::GEN, 0).pow((P as u64 - 1) / N as u64 * j as u64);
            for (row, limb) in f.chunks_exact(K).zip(leaf.chunks_exact(4)) {
                let v = row.iter().rev().fold(F::ZERO, |s, &c| s * x + F(c, 0));
                assert_eq!(v.0.to_le_bytes().as_slice(), limb);
            }
            assert!(column(j, leaf, &z, &g1, &l, &g2));
            let mut bad = leaf.to_vec();
            bad[..4].copy_from_slice(&P.to_le_bytes());
            assert!(!column(j, &bad, &z, &g1, &l, &g2));
            let mut changed = g1.clone();
            changed[0] = add(changed[0], 1);
            assert!(!column(j, leaf, &z, &changed, &l, &g2));
            let mut changed = g2.clone();
            changed[0] = add(changed[0], 1);
            assert!(!column(j, leaf, &z, &g1, &l, &changed));
        }
    }
}
