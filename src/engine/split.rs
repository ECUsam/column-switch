//! Split a product of query factors at the top few levels. Descendants
//! with common low address bits share their evaluated parent.
//! Scratch persists across calls, but validity bits never do.
use super::*;
use std::cell::RefCell;

thread_local! {
    static BUFFER: RefCell<Vec<[E;2]>> = const { RefCell::new(Vec::new()) };
}

// Four moments of one coordinate, reducing only the final four results.
// Each carry is worth 2^128 = -2^32 mod p. At most 36 products
// contribute to each lane, so the signed fold stays in (-p, 2p).
#[inline(always)]
fn four_dot(parent: &[E], coeff: &[[F; 4]], limb: impl Fn(E) -> F) -> [F; 4] {
    debug_assert!(parent.len() <= 36 && parent.len() == coeff.len());
    let mut raw = [0u128; 4];
    let mut carries = [0u64; 4];
    for (&v, ws) in parent.iter().zip(coeff) {
        let x = limb(v).0 as u128;
        for t in 0..4 {
            let (z, carry) = raw[t].overflowing_add(x * ws[t].0 as u128);
            raw[t] = z;
            carries[t] += carry as u64;
        }
    }
    const EPS: u64 = 0xffff_ffff;
    std::array::from_fn(|i| {
        let h = (raw[i] >> 64) as u64;
        let z = raw[i] as u64 as i128 + ((h & EPS) * EPS) as i128
            - (h >> 32) as i128
            - ((carries[i] as i128) << 32);
        let z = (z as u64).wrapping_add(((z >> 64) as u64).wrapping_mul(EPS));
        F(z.wrapping_add((z >= P) as u64 * EPS))
    })
}

#[cfg(test)]
#[test]
fn four_dot_carries() {
    let mut rng = Tape::new(b"terminal four-dot carry");
    for width in [1, 25, 26, 30, 31, 32, 33, 36] {
        for _ in 0..12 {
            let xs: Vec<_> = (0..width).map(|_| E(F(P - 1), rng.base(), F(0))).collect();
            let ws: Vec<_> = (0..width)
                .map(|_| [F(P - 1), F(1), rng.base(), F(0)])
                .collect();
            for limb in [0, 1, 2] {
                let get = |x: E| [x.0, x.1, x.2][limb];
                let expected = std::array::from_fn(|i| {
                    xs.iter()
                        .zip(&ws)
                        .fold(F(0), |v, (&x, w)| v + get(x) * w[i])
                });
                assert_eq!(four_dot(&xs, &ws, get), expected);
            }
        }
    }
}

impl Code {
    // Same two-layer identity as split::<2>. Evaluate only the dense
    // bottom part sequentially, then visit the sparse frontier on demand.
    // All challenge-dependent state is rebuilt for every call.
    pub(super) fn split_four(&self, done: &[E], terms: &[(usize, E)]) -> Option<E> {
        let m = self.mix.as_ref()?;
        const WIDTH: usize = 36;
        let levels = self.slopes.len();
        if levels < 2
            || m.width > WIDTH
            || m.base != 4
            || !self.kind.paired()
            || !self.b.is_power_of_two()
            || self.n() > 32 * terms.len() * m.width
            || done.len() != levels + 2
        {
            return self.terminal_columns_inner::<true>(done, terms);
        }
        let stop = self.n() / 4;
        let base = 4 * self.b;
        let dense = ((terms.len() * m.width).next_power_of_two() / 4).clamp(base, stop);
        let mut seen = vec![0u64; stop.div_ceil(64)];
        let top = &self.slopes[levels - 1];
        let next = &self.slopes[levels - 2];
        BUFFER.with(|cell| {
            let mut scratch = cell.borrow_mut();
            if scratch.len() < stop {
                scratch.resize(stop, [E::ZERO; 2]);
            }
            let cache = &mut scratch[..stop];
            // In the second half of the seed table, u increases by 1
            // and t stays unchanged. Share the first multiplication.
            for i in 0..base / 2 {
                let (u, t) = self.mds_params(i);
                let v = E::ONE.madd(done[levels + 1], t - F::ONE);
                let delta = v * done[levels];
                let lo = v.madd(delta, u - F::ONE);
                cache[i][0] = lo;
                cache[i + base / 2][0] = lo + delta;
            }
            for (l, slopes) in self.slopes.iter().enumerate() {
                let len = slopes.len();
                if len >= dense {
                    break;
                }
                let (low, high) = cache.split_at_mut(len);
                for ((x, y), &slope) in low.iter_mut().zip(high).zip(slopes.iter()) {
                    let d = x[0] * done[levels - 1 - l];
                    x[0] = x[0].madd(d, slope - F::ONE);
                    y[0] = x[0] + d;
                }
            }
            let mut parent = [E::ZERO; WIDTH];
            let mut coeff = [[F(0); 4]; WIDTH];
            let mut ans = E::ZERO;
            for &(j, g) in terms {
                let mut tmp = ([0u32; 36], [F(0); 36]);
                let (keys, weights) = self.row_data(m, j, &mut tmp);
                for (i, (&key, &w)) in keys.iter().zip(weights).enumerate() {
                    let key = key as usize;
                    let mut len = stop;
                    let mut v = loop {
                        if len == dense {
                            break cache[key & (dense - 1)][0];
                        }
                        let half = len / 2;
                        let idx = half + (key & (half - 1));
                        if seen[idx / 64] & (1u64 << (idx % 64)) != 0 {
                            break cache[idx][usize::from(key & half != 0)];
                        }
                        len = half;
                    };
                    while len < stop {
                        let l = (len.trailing_zeros() - base.trailing_zeros()) as usize;
                        let p = key & (len - 1);
                        let delta = v * done[levels - 1 - l];
                        let lo = v.madd(delta, self.slopes[l][p] - F::ONE);
                        let hi = lo + delta;
                        cache[len + p] = [lo, hi];
                        seen[(len + p) / 64] |= 1u64 << ((len + p) % 64);
                        v = if key & len == 0 { lo } else { hi };
                        len *= 2;
                    }
                    parent[i] = v;
                    let a = top[key & (top.len() - 1)] - F((key & top.len() == 0) as u64);
                    let b = next[key & (next.len() - 1)] - F((key & next.len() == 0) as u64);
                    let wa = w * a;
                    coeff[i] = [w, wa, w * b, wa * b];
                }
                let xs = &parent[..m.width];
                let ws = &coeff[..m.width];
                let x = four_dot(xs, ws, |v| v.0);
                let y = four_dot(xs, ws, |v| v.1);
                let z = four_dot(xs, ws, |v| v.2);
                let f = |i: usize| E(x[i], y[i], z[i]);
                let s0 = f(0) + done[1] * f(2);
                let s1 = f(1) + done[1] * f(3);
                ans += g * (s0 + done[0] * s1);
            }
            Some(ans)
        })
    }
}

impl Code {
    pub(super) fn split<const D: usize>(&self, done: &[E], terms: &[(usize, E)]) -> Option<E> {
        let m = self.mix.as_ref()?;
        const WIDTH: usize = 36;
        let levels = self.slopes.len();
        if !(1..=3).contains(&D)
            || levels < D
            || m.width > WIDTH
            || m.base != 4
            || !self.kind.paired()
            || !self.b.is_power_of_two()
            || self.n() > 32 * terms.len() * m.width
            || done.len() != levels + 2
        {
            return self.terminal_columns_inner::<true>(done, terms);
        }
        let first = done[levels];
        let second = done[levels + 1];
        let base = 4 * self.b;
        let stop = self.n() >> D;
        let seed = (0..base)
            .map(|j| {
                let (a, b) = self.mds_params(j);
                E::ONE.madd(first, a - F::ONE) * E::ONE.madd(second, b - F::ONE)
            })
            .collect::<Vec<_>>();
        let mut seen = vec![0u64; stop.div_ceil(64)];
        BUFFER.with(|cell| {
            let mut scratch = cell.borrow_mut();
            if scratch.len() < stop {
                scratch.resize(stop, [E::ZERO; 2]);
            }
            let cache = &mut scratch[..stop];
            let mut ans = E::ZERO;
            let mut parent = [E::ZERO; WIDTH];
            let mut coeff = [[F(0); WIDTH]; 8];
            for &(j, g) in terms {
                let off = j * m.width;
                let keys = &m.indices[off..off + m.width];
                let weights = &m.coeff[off..off + m.width];
                for (i, (&key, &w)) in keys.iter().zip(weights).enumerate() {
                    let key = key as usize;
                    let mut len = stop;
                    let mut v = loop {
                        if len == base {
                            break seed[key & (base - 1)];
                        }
                        let half = len / 2;
                        let idx = half + (key & (half - 1));
                        if seen[idx / 64] & (1u64 << (idx % 64)) != 0 {
                            break cache[idx][usize::from(key & half != 0)];
                        }
                        len = half;
                    };
                    while len < stop {
                        let l = (len.trailing_zeros() - base.trailing_zeros()) as usize;
                        let p = key & (len - 1);
                        let delta = v * done[levels - 1 - l];
                        let lo = v.madd(delta, self.slopes[l][p] - F::ONE);
                        let hi = lo + delta;
                        cache[len + p] = [lo, hi];
                        seen[(len + p) / 64] |= 1u64 << ((len + p) % 64);
                        v = if key & len == 0 { lo } else { hi };
                        len *= 2;
                    }
                    parent[i] = v;
                    coeff[0][i] = w;
                    for l in 0..D {
                        let row = &self.slopes[levels - 1 - l];
                        let slope = row[key & (row.len() - 1)];
                        let diff = if key & row.len() == 0 {
                            slope - F::ONE
                        } else {
                            slope
                        };
                        for mask in 0..(1 << l) {
                            coeff[mask + (1 << l)][i] = coeff[mask][i] * diff;
                        }
                    }
                }
                let mut sums = [E::ZERO; 8];
                for mask in 0..(1 << D) {
                    for (xs, ws) in parent[..m.width]
                        .chunks(32)
                        .zip(coeff[mask][..m.width].chunks(32))
                    {
                        sums[mask] += E::dot(xs, ws);
                    }
                }
                for l in (0..D).rev() {
                    for mask in 0..(1 << l) {
                        sums[mask] += done[l] * sums[mask + (1 << l)];
                    }
                }
                ans += g * sums[0];
            }
            Some(ans)
        })
    }
}
