//! F = Fp[z]/(z²-NR), E = F[u]/(u³-C). BabyBear uses (NR,C)=(11,2),
//! KoalaBear uses (3,1+z). Raw F constructors require residues below P.
//! Persisted elements are decoded via take(), rejecting noncanonical limbs.
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

#[cfg(feature = "baby")]
pub const P: u32 = 2013265921;
#[cfg(not(feature = "baby"))]
pub const P: u32 = 2130706433;
pub const NAME: &str = if cfg!(feature = "baby") {
    "BabyBear"
} else {
    "KoalaBear"
};

#[repr(C)]
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
pub struct F(pub u32, pub u32);

#[repr(C)]
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
pub struct E(pub F, pub F, pub F);

#[inline(always)]
const fn plus(a: u32, b: u32) -> u32 {
    let c = a + b;
    if c >= P {
        c - P
    } else {
        c
    }
}
#[inline(always)]
const fn minus(a: u32, b: u32) -> u32 {
    if a < b {
        a + P - b
    } else {
        a - b
    }
}
#[inline(always)]
const fn prod(a: u32, b: u32) -> u64 {
    a as u64 * b as u64
}

#[inline(always)]
const fn red(a: u64) -> u32 {
    (a % P as u64) as u32
}

// Trim a 62-bit product before weighting by 11. Keeping 59 low bits
// bounds 11 * trim(a) + b by 11*(2^59+8*2^31)+2^62 < 2^64.
#[inline(always)]
const fn trim(a: u64) -> u64 {
    (a & ((1 << 59) - 1)) + (a >> 59) * ((1u64 << 59) % P as u64)
}

impl F {
    pub const NR: u32 = if cfg!(feature = "baby") { 11 } else { 3 };
    pub const GEN: u32 = if cfg!(feature = "baby") { 31 } else { 3 };
    pub const ZERO: Self = Self(0, 0);
    pub const ONE: Self = Self(1, 0);
    pub const SIZE: usize = 8;
    #[inline(always)]
    pub const fn from_u32(x: u32) -> Self {
        F(x % P, 0)
    }
    #[inline(always)]
    const fn mul_q(self, y: Self) -> Self {
        let b = prod(self.1, y.1);
        let b = if Self::NR == 11 { trim(b) } else { b };
        F(
            red(prod(self.0, y.0) + Self::NR as u64 * b),
            red(prod(self.0, y.1) + prod(self.1, y.0)),
        )
    }
    pub const fn pow(mut self, mut n: u64) -> Self {
        let mut y = F::ONE;
        while n != 0 {
            if n & 1 != 0 {
                y = y.mul_q(self);
            }
            self = self.mul_q(self);
            n >>= 1;
        }
        y
    }
    #[inline(always)]
    pub const fn frob(self) -> Self {
        F(self.0, minus(0, self.1))
    }
    pub fn take(data: &mut &[u8]) -> Option<F> {
        let (v, rest) = data.split_at_checked(8)?;
        let a = u32::from_le_bytes(v[..4].try_into().ok()?);
        let b = u32::from_le_bytes(v[4..].try_into().ok()?);
        if a >= P || b >= P {
            return None;
        }
        *data = rest;
        Some(F(a, b))
    }
    #[inline(always)]
    pub fn store_at(self, b: &mut [u8]) {
        b[..4].copy_from_slice(&self.0.to_le_bytes());
        b[4..8].copy_from_slice(&self.1.to_le_bytes());
    }
    #[inline]
    pub fn put(self, b: &mut Vec<u8>) {
        b.extend(self.0.to_le_bytes());
        b.extend(self.1.to_le_bytes());
    }
}

impl E {
    pub const ZERO: Self = Self(F::ZERO, F::ZERO, F::ZERO);
    pub const ONE: Self = Self(F::ONE, F::ZERO, F::ZERO);
    pub const SIZE: usize = 24;
    pub const C: F = if cfg!(feature = "baby") {
        F(2, 0)
    } else {
        F(1, 1)
    };
    #[inline(always)]
    pub const fn from_u32(x: u32) -> Self {
        E(F::from_u32(x), F::ZERO, F::ZERO)
    }
    pub fn pow(mut self, mut n: u64) -> Self {
        let mut y = E::ONE;
        while n != 0 {
            if n & 1 != 0 {
                y *= self;
            }
            self *= self;
            n >>= 1;
        }
        y
    }
    // u^p=C^floor(p/3) u^(p mod 3), and the p² map is diagonal.
    const U: F = Self::C.pow(P as u64 / 3);
    const V: F = Self::C.pow((2 * P as u64) / 3);
    const S: F = Self::C.pow((P as u64 * P as u64 - 1) / 3);
    const S2: F = Self::S.mul_q(Self::S);
    #[inline(always)]
    fn frob_scaled(self, m1: F, m2: F) -> Self {
        let (a, b) = if P % 3 == 1 {
            (self.1, self.2)
        } else {
            (self.2, self.1)
        };
        E(self.0.frob(), a.frob() * m1, b.frob() * m2)
    }
    #[inline(always)]
    pub fn frob(self) -> Self {
        if P % 3 == 1 {
            self.frob_scaled(Self::U, Self::V)
        } else {
            self.frob_scaled(Self::V, Self::U)
        }
    }
    #[inline(always)]
    pub fn inv_frob(self) -> Self {
        // frob^{-1} = frob^4 after frob. S is a primitive cube root.
        const M1: F = (if P % 3 == 1 { E::U } else { E::V }).mul_q(E::S2);
        const M2: F = (if P % 3 == 1 { E::V } else { E::U }).mul_q(E::S);
        self.frob_scaled(M1, M2)
    }
    /// Recover both unpacked rows. The trace-dual basis is (1/2,z/(2 NR)),
    /// and the second entry is anti-invariant under p.
    pub fn unpack(self, a1: E) -> [E; 2] {
        const HALF: F = F((P + 1) / 2, 0);
        const DUAL: F = F(0, F(2 * F::NR, 0).pow((P - 2) as u64).0);
        let b = a1.frob();
        [(self + b) * HALF, (self - b) * DUAL]
    }
    pub fn take(data: &mut &[u8]) -> Option<Self> {
        let mut v = *data;
        let y = E(F::take(&mut v)?, F::take(&mut v)?, F::take(&mut v)?);
        *data = v;
        Some(y)
    }
    #[inline(always)]
    pub fn store_at(self, b: &mut [u8]) {
        self.0.store_at(&mut b[..8]);
        self.1.store_at(&mut b[8..16]);
        self.2.store_at(&mut b[16..24]);
    }
    #[inline]
    pub fn put(self, b: &mut Vec<u8>) {
        self.0.put(b);
        self.1.put(b);
        self.2.put(b);
    }
}

impl From<F> for E {
    #[inline(always)]
    fn from(x: F) -> Self {
        E(x, F::ZERO, F::ZERO)
    }
}
impl Add for F {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        F(plus(self.0, rhs.0), plus(self.1, rhs.1))
    }
}
impl Sub for F {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        F(minus(self.0, rhs.0), minus(self.1, rhs.1))
    }
}
impl Mul for F {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_q(rhs)
    }
}
impl Add for E {
    type Output = Self;
    #[inline(always)]
    fn add(self, r: Self) -> Self {
        E(self.0 + r.0, self.1 + r.1, self.2 + r.2)
    }
}
impl Sub for E {
    type Output = Self;
    #[inline(always)]
    fn sub(self, r: Self) -> Self {
        E(self.0 - r.0, self.1 - r.1, self.2 - r.2)
    }
}
impl Mul<F> for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, r: F) -> Self {
        E(self.0 * r, self.1 * r, self.2 * r)
    }
}

// Accumulate each coordinate before its only modular reduction. Each
// output collects at most three quadratic products with individual
// terms <2^62 weighted by <=22. Even 12*22*2^62 < 2^71.
#[inline(always)]
fn limb(x: u128) -> u32 {
    const R: u64 = (1u64 << 62) % P as u64;
    red((x as u64 & ((1u64 << 62) - 1)) + ((x >> 62) as u64) * R)
}
#[inline(always)]
fn quad(a: F, b: F) -> (u128, u128) {
    (
        prod(a.0, b.0) as u128 + F::NR as u128 * prod(a.1, b.1) as u128,
        (prod(a.0, b.1) + prod(a.1, b.0)) as u128,
    )
}
#[inline(always)]
fn plus_q((a, b): (u128, u128), (c, d): (u128, u128)) -> (u128, u128) {
    (a + c, b + d)
}
#[inline(always)]
fn times_c((a, b): (u128, u128)) -> (u128, u128) {
    if cfg!(feature = "baby") {
        (2 * a, 2 * b)
    } else {
        (a + 3 * b, a + b)
    }
}
#[inline(always)]
fn reduced((a, b): (u128, u128)) -> F {
    F(limb(a), limb(b))
}

impl Mul for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let E(a, b, c) = self;
        let E(d, e, f) = rhs;
        let d0 = quad(a, d);
        let d1 = plus_q(quad(a, e), quad(b, d));
        let d2 = plus_q(plus_q(quad(a, f), quad(b, e)), quad(c, d));
        let d3 = plus_q(quad(b, f), quad(c, e));
        let d4 = quad(c, f);
        E(
            reduced(plus_q(d0, times_c(d3))),
            reduced(plus_q(d1, times_c(d4))),
            reduced(d2),
        )
    }
}

macro_rules! ops {
    ($t:ty) => {
        impl AddAssign for $t {
            #[inline(always)]
            fn add_assign(&mut self, b: Self) {
                *self = *self + b;
            }
        }
        impl SubAssign for $t {
            #[inline(always)]
            fn sub_assign(&mut self, b: Self) {
                *self = *self - b;
            }
        }
        impl MulAssign for $t {
            #[inline(always)]
            fn mul_assign(&mut self, b: Self) {
                *self = *self * b;
            }
        }
        impl Neg for $t {
            type Output = Self;
            #[inline(always)]
            fn neg(self) -> Self {
                Self::ZERO - self
            }
        }
    };
}
ops!(F);
ops!(E);

#[cfg(test)]
mod tests {
    use super::*;

    // Independent multiplication by scalar convolution, then polynomial
    // reduction by u³ − C and z² − NR, in that order.
    fn reference(x: E, y: E) -> E {
        let mut t = [[0u128; 4]; 5];
        for (i, a) in [x.0, x.1, x.2].iter().enumerate() {
            for (j, b) in [y.0, y.1, y.2].iter().enumerate() {
                for (s, v) in [a.0, a.1].iter().enumerate() {
                    for (r, w) in [b.0, b.1].iter().enumerate() {
                        t[i + j][s + r] += *v as u128 * *w as u128;
                    }
                }
            }
        }
        for i in 3..5 {
            for j in 0..3 {
                t[i - 3][j] += t[i][j] * E::C.0 as u128;
                t[i - 3][j + 1] += t[i][j] * E::C.1 as u128;
            }
        }
        let component = |v: [u128; 4]| {
            let a = |j: usize| ((v[j] + F::NR as u128 * v[j + 2]) % P as u128) as u32;
            F(a(0), a(1))
        };
        E(component(t[0]), component(t[1]), component(t[2]))
    }
    fn rand(seed: &mut u64) -> E {
        let mut next = || {
            *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (*seed >> 32) as u32 % P
        };
        E(F(next(), next()), F(next(), next()), F(next(), next()))
    }

    #[test]
    fn field_parameters() {
        assert_eq!(std::mem::size_of::<F>(), 8);
        assert_eq!(std::mem::size_of::<E>(), 24);
        let mut n = P - 1;
        let g = F(F::GEN, 0);
        assert_eq!(g.pow((P - 1) as u64), F::ONE);
        for j in 2..=46341u32 {
            assert_ne!(P % j, 0);
            if n % j == 0 {
                assert_ne!(g.pow(((P - 1) / j) as u64), F::ONE);
                while n % j == 0 {
                    n /= j;
                }
            }
        }
        assert_eq!(n, 1);
        assert_eq!(F(F::NR, 0).pow(((P - 1) / 2) as u64), -F::ONE);
        assert_ne!(E::C, F::ZERO);
        assert_ne!(E::C.pow((P as u64 * P as u64 - 1) / 3), F::ONE);
        assert_eq!(E(F::ZERO, F::ONE, F::ZERO).pow(3), E::from(E::C));
    }

    #[test]
    fn tower_arithmetic() {
        let top = F(P - 1, P - 1);
        let edge = [
            E::ZERO,
            E::ONE,
            -E::ONE,
            E(top, top, top),
            E(F(0, P - 1), top, F(P - 1, 0)),
        ];
        let check = |x: E, y: E| {
            assert_eq!(x * y, reference(x, y));
            assert_eq!(x * y.0, reference(x, E::from(y.0)));
            assert_eq!((x + y) - y, x);
            assert_eq!(x.frob(), x.pow(P as u64));
            assert_eq!(x.frob().inv_frob(), x);
            assert_eq!(x.inv_frob().frob(), x);
            assert_eq!(x.frob().frob().frob().frob().frob().frob(), x);
        };
        for x in edge {
            for y in edge {
                check(x, y);
            }
        }
        let mut seed = 12;
        for _ in 0..1024 {
            check(rand(&mut seed), rand(&mut seed));
        }
    }

    #[test]
    fn dual_reconstruction() {
        let mut seed = 73;
        let mut a = [E::ZERO; 2];
        let mut direct = [E::ZERO; 2];
        for _ in 0..257 {
            let w = rand(&mut seed);
            let x = rand(&mut seed).0;
            a[0] += w * x;
            a[1] += w.inv_frob() * x;
            direct[0] += w * F(x.0, 0);
            direct[1] += w * F(x.1, 0);
            assert_eq!(a[0].unpack(a[1]), direct);
        }
    }

    #[test]
    fn canonical_codec() {
        let x = E(F(0, P - 1), F(1, P - 2), F(P - 1, 0));
        let mut bytes = Vec::new();
        x.put(&mut bytes);
        let mut buf = [0u8; 24];
        x.store_at(&mut buf);
        assert_eq!(bytes, buf);
        bytes.push(19);
        let mut v = bytes.as_slice();
        assert_eq!(E::take(&mut v), Some(x));
        assert_eq!(v, [19]);
        for n in 0..24 {
            let mut t = &buf[..n];
            assert_eq!(E::take(&mut t), None);
            assert_eq!(t.len(), n);
        }
        for j in 0..6 {
            let mut bad = buf;
            bad[4 * j..4 * j + 4].copy_from_slice(&P.to_le_bytes());
            let mut t = &bad[..];
            assert_eq!(E::take(&mut t), None);
            assert_eq!(t.len(), 24);
        }
    }
}
