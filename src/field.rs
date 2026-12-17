//! Goldilocks, canonical residues. E = F[u]/(u^3-2).
use std::ops::{Add, AddAssign, Mul, Sub};
pub const P: u64 = 0xffff_ffff_0000_0001;
const EPS: u64 = 0xffff_ffff;
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct F(pub u64);
impl F {
    pub const ONE: F = F(1);
    #[inline(always)]
    pub fn add(self, b: F) -> F {
        // b <= p-1, so b+EPS fits. Carry is equivalent to self+b >= p.
        let (r, carry) = self.0.overflowing_add(b.0 + EPS);
        F(if carry { r } else { self.0.wrapping_add(b.0) })
    }
    #[inline(always)]
    pub fn sub(self, b: F) -> F {
        let (s, c) = self.0.overflowing_sub(b.0);
        F(s.wrapping_sub(c as u64 * EPS))
    }
    #[inline(always)]
    pub fn mul(self, b: F) -> F {
        Self::reduce(self.0 as u128 * b.0 as u128)
    }
    #[inline(always)]
    fn reduce(z: u128) -> F {
        let lo = z as u64;
        let hi = (z >> 64) as u64;
        // 2^64 = 2^32-1, 2^96 = -1. Signed fold high word is -1, 0 or 1.
        let t = lo as i128 + ((hi & EPS) * EPS) as i128 - (hi >> 32) as i128;
        let t = (t as u64).wrapping_add(((t >> 64) as u64).wrapping_mul(EPS));
        F(t.wrapping_add((t >= P) as u64 * EPS))
    }
    pub fn take(data: &mut &[u8]) -> Option<F> {
        let (a, b) = data.split_at_checked(8)?;
        *data = b;
        let v = u64::from_le_bytes(a.try_into().ok()?);
        (v < P).then_some(F(v))
    }
    pub fn put(self, out: &mut Vec<u8>) {
        out.extend(self.0.to_le_bytes())
    }
}
impl Add for F {
    type Output = Self;
    #[inline(always)]
    fn add(self, x: Self) -> Self {
        self.add(x)
    }
}
impl Mul for F {
    type Output = Self;
    #[inline(always)]
    fn mul(self, x: Self) -> Self {
        self.mul(x)
    }
}
impl Sub for F {
    type Output = Self;
    #[inline(always)]
    fn sub(self, x: Self) -> Self {
        self.sub(x)
    }
}

#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
pub struct E(pub F, pub F, pub F);
impl From<F> for E {
    #[inline]
    fn from(x: F) -> Self {
        Self(x, F(0), F(0))
    }
}
impl E {
    pub const ZERO: E = E(F(0), F(0), F(0));
    pub const ONE: E = E(F(1), F(0), F(0));
    pub fn take(data: &mut &[u8]) -> Option<Self> {
        Some(E(F::take(data)?, F::take(data)?, F::take(data)?))
    }
    pub fn put(self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
        self.2.put(out)
    }
}
impl Add for E {
    type Output = Self;
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        E(self.0 + b.0, self.1 + b.1, self.2 + b.2)
    }
}
impl Sub for E {
    type Output = Self;
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        E(self.0 - b.0, self.1 - b.1, self.2 - b.2)
    }
}
impl AddAssign for E {
    #[inline(always)]
    fn add_assign(&mut self, b: Self) {
        *self = *self + b
    }
}
impl Mul<F> for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, b: F) -> Self {
        E(self.0 * b, self.1 * b, self.2 * b)
    }
}
impl Mul for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, b: Self) -> Self {
        let E(x, y, z) = self;
        let E(u, v, w) = b;
        // In each of the three schoolbook coefficients, split each raw product
        // into low and high halves before adding. Both sums are < 5 * 2^64.
        // Since 2^64 = EPS mod P, the folded sum is < 5 * 2^96.
        #[inline(always)]
        fn raw(x: F, y: F) -> u128 {
            x.0 as u128 * y.0 as u128
        }
        #[inline(always)]
        fn accu<const A: u32, const B: u32>(x: u128, y: u128, z: u128) -> F {
            let low = x as u64 as u128 + ((y as u64 as u128) << A) + ((z as u64 as u128) << B);
            let high = (x >> 64) + ((y >> 64) << A) + ((z >> 64) << B);
            let folded = low + high * (EPS as u128);
            let lo = folded as u64;
            let hi = (folded >> 64) as u64;
            // 2^96 = -1 mod P. Hence -EPS <= v <= 2^65 - 2^33.
            // If v < 0, the correction gives P+v. If v >= 2^64, it
            // gives v-P < P. Only 0 <= v < 2^64 may still need a subtraction.
            let v = lo as i128 + ((hi & EPS) * EPS) as i128 - (hi >> 32) as i128;
            let v = (v as u64).wrapping_add(((v >> 64) as u64).wrapping_mul(EPS));
            F(v.wrapping_add((v >= P) as u64 * EPS))
        }
        E(
            accu::<1, 1>(raw(x, u), raw(y, w), raw(z, v)),
            accu::<0, 1>(raw(x, v), raw(y, u), raw(z, w)),
            accu::<0, 0>(raw(x, w), raw(y, v), raw(z, u)),
        )
    }
}
// Accumulate low and high halves separately, then fold 2^64 to EPS.
// For 32 products each accumulator is < 2^69 and the final sum < 2^102.
#[inline(always)]
fn dot32<T: Copy>(x: &[T], w: &[F], limb: impl Fn(T) -> F) -> F {
    let (mut lo, mut hi) = (0u128, 0u128);
    for (&v, &a) in x.iter().zip(w).take(32) {
        let z = limb(v).0 as u128 * a.0 as u128;
        lo += z as u64 as u128;
        hi += z >> 64;
    }
    F::reduce(lo + hi * (EPS as u128))
}
pub trait Scalar: Copy + Default + Add<Output = Self> + Mul<F, Output = Self> {
    fn dot(x: &[Self], w: &[F]) -> Self;
    #[inline]
    fn mixed_row<const R: usize>(cols: &[[Self; R]], ids: &[u32], weights: &[F]) -> [Self; R] {
        mixed_original(cols, ids, weights)
    }
    const SIZE: usize;
    fn madd(self, v: Self, t: F) -> Self;
    fn store_at(self, b: &mut [u8]);
}
#[inline]
fn mixed_original<T: Scalar, const R: usize>(
    cols: &[[T; R]],
    ids: &[u32],
    weights: &[F],
) -> [T; R] {
    let mut result = [T::default(); R];
    for (&idx, &w) in ids.iter().zip(weights) {
        let v = &cols[idx as usize];
        for r in 0..R {
            result[r] = result[r].madd(v[r], w);
        }
    }
    result
}

// Up to 36 products sum to low + carry * 2^128 with carry <= 35.
// Since 2^128 = -2^32 mod p, a single subtraction corrects all carries.
#[inline(always)]
fn limb_add(s: &mut u128, high: &mut u64, x: F, w: F) {
    let (v, c) = s.overflowing_add((x.0 as u128) * (w.0 as u128));
    *s = v;
    *high += c as u64;
}
impl Scalar for F {
    const SIZE: usize = 8;
    #[inline(always)]
    fn dot(x: &[Self], w: &[F]) -> Self {
        dot32(x, w, |v| v)
    }
    #[inline(always)]
    fn madd(self, v: Self, t: F) -> Self {
        // (p-1)^2+(p-1) is below 2^128.
        F::reduce(v.0 as u128 * t.0 as u128 + self.0 as u128)
    }
    #[inline(always)]
    fn store_at(self, b: &mut [u8]) {
        b.copy_from_slice(&self.0.to_le_bytes())
    }
}
impl Scalar for E {
    const SIZE: usize = 24;
    #[inline]
    fn mixed_row<const R: usize>(cols: &[[E; R]], ids: &[u32], weights: &[F]) -> [E; R] {
        if R != 8 || ids.len() > 36 {
            return mixed_original(cols, ids, weights);
        }
        assert_eq!(ids.len(), weights.len());
        let mut low = [[0u128; 3]; R];
        let mut high = [[0u64; 3]; R];
        for (&idx, &w) in ids.iter().zip(weights) {
            let col = &cols[idx as usize];
            for r in 0..R {
                limb_add(&mut low[r][0], &mut high[r][0], col[r].0, w);
                limb_add(&mut low[r][1], &mut high[r][1], col[r].1, w);
                limb_add(&mut low[r][2], &mut high[r][2], col[r].2, w);
            }
        }
        std::array::from_fn(|r| {
            let get = |j: usize| F::reduce(low[r][j]) - F(high[r][j] << 32);
            E(get(0), get(1), get(2))
        })
    }
    #[inline(always)]
    fn dot(x: &[Self], w: &[F]) -> Self {
        E(
            dot32(x, w, |v| v.0),
            dot32(x, w, |v| v.1),
            dot32(x, w, |v| v.2),
        )
    }
    #[inline(always)]
    fn madd(self, v: Self, t: F) -> Self {
        E(
            self.0.madd(v.0, t),
            self.1.madd(v.1, t),
            self.2.madd(v.2, t),
        )
    }
    #[inline(always)]
    fn store_at(self, b: &mut [u8]) {
        self.0.store_at(&mut b[..8]);
        self.1.store_at(&mut b[8..16]);
        self.2.store_at(&mut b[16..]);
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn delayed_tail_matches_reference() {
        let top = F(P - 1);
        let edge = vec![[E(top, top, top); 8]];
        assert_eq!(
            E::mixed_row(&edge, &[0; 36], &[top; 36]),
            [E(F(36), F(36), F(36)); 8]
        );
        let mut state = 0x7419_dca1_d7cc_5f13u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            F(state % P)
        };
        let cols: Vec<[E; 8]> = (0..113)
            .map(|_| std::array::from_fn(|_| E(next(), next(), next())))
            .collect();
        for width in [0, 1, 25, 26, 30, 32, 33, 36, 37, 74] {
            for _ in 0..100 {
                let ids: Vec<u32> = (0..width).map(|_| (next().0 % 113) as u32).collect();
                let weights: Vec<F> = (0..width).map(|_| next()).collect();
                assert_eq!(
                    E::mixed_row(&cols, &ids, &weights),
                    mixed_original(&cols, &ids, &weights)
                );
            }
        }
    }
    #[test]
    fn fused_accumulation() {
        let x = [E(F(P - 1), F(P - 2), F(P - 3)); 32];
        let w = [F(P - 1); 32];
        assert_eq!(E::dot(&x, &w), E(F(32), F(64), F(96)));
    }
    #[test]
    fn cubic_boundary_products() {
        let edge = [0, 1, EPS, EPS + 1, P - EPS, P - 2, P - 1].map(F);
        let mut vectors = Vec::new();
        for x in edge {
            for y in edge {
                for z in edge {
                    vectors.push(E(x, y, z));
                }
            }
        }
        for &a in &vectors {
            for &b in &vectors {
                let E(x, y, z) = a;
                let E(u, v, w) = b;
                assert_eq!(
                    a * b,
                    E(
                        x * u + F(2) * (y * w + z * v),
                        x * v + y * u + F(2) * z * w,
                        x * w + y * v + z * u
                    )
                );
            }
        }
    }
    #[test]
    fn check_field() {
        let mut r = 1u64;
        let mut next = || {
            r = r.wrapping_mul(6364136223846793005).wrapping_add(1);
            r % P
        };
        let mut vals = vec![0, 1, 2, EPS, EPS + 1, P - 1, P - 2, P - EPS];
        vals.extend((0..500).map(|_| next()));
        let p = P as u128;
        for &x in &vals {
            for &y in &vals {
                let (a, b) = (x as u128, y as u128);
                assert_eq!(F(P - 1).madd(F(x), F(y)).0 as u128, (a * b + p - 1) % p);
                assert_eq!((F(x) * F(y)).0 as u128, (a * b) % p);
                assert_eq!((F(x) + F(y)).0 as u128, (a + b) % p);
                assert_eq!((F(x) - F(y)).0 as u128, (p + a - b) % p);
            }
        }
        let (mut a, mut b, mut e) = (F::ONE, F(2), (P - 1) / 3);
        while e > 0 {
            if e & 1 != 0 {
                a = a * b
            }
            b = b * b;
            e >>= 1;
        }
        assert_ne!(a, F::ONE);
        for _ in 0..100_000 {
            let a = E(F(next()), F(next()), F(next()));
            let b = E(F(next()), F(next()), F(next()));
            let E(x, y, z) = a;
            let E(u, v, w) = b;
            assert_eq!(
                a * b,
                E(
                    x * u + F(2) * (y * w + z * v),
                    x * v + y * u + F(2) * z * w,
                    x * w + y * v + z * u
                )
            );
        }
    }
}
