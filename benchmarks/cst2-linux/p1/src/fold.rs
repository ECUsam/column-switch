//! The first fold in each group has an endpoint-preserving quartic mask.
//! Coordinates and fold challenges always run from high bits to low bits.
use crate::field::E;
use rayon::prelude::*;

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
mod packed;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
pub(crate) mod simd;

// Each output chunk can be seeded independently. Interleave the geometric
// progressions within a chunk to avoid a long chain of dependent products.
pub fn direction(z: &[E], n: usize) -> Vec<E> {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if n >= 128 && n % 4 == 0 && z.len() <= 64 {
        return packed::direction(z, n);
    }
    scalar_direction(z, n)
}

fn scalar_direction(z: &[E], n: usize) -> Vec<E> {
    let mut h = vec![E::ZERO; n];
    let chunk = (n / (4 * rayon::current_num_threads())).clamp(128, 1024);
    h.par_chunks_mut(chunk).enumerate().for_each(|(i, dst)| {
        let offset = i * chunk + 2;
        let mut next: Vec<_> = z
            .iter()
            .enumerate()
            .map(|(j, &v)| v.pow((offset + j) as u64))
            .collect();
        for y in dst {
            let mut sum = E::ZERO;
            for (a, &v) in next.iter_mut().zip(z) {
                sum += *a;
                *a = *a * v;
            }
            *y = sum;
        }
    });
    h
}

// MLE of the correction added after this fold. A geometric progression
// with ratio a has the tensor factors (1, a^(2^i)), starting at the LSB.
// Squaring once per bit leaves a^(n/2), the ratio of the two half vectors.
pub fn dir_eval(z: &[E], t: E, point: &[E]) -> E {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    return crate::code::eval_avx::dir_eval_avx(z, t, point);
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    dir_eval_scalar(z, t, point)
}
#[cfg_attr(all(target_arch = "x86_64", target_feature = "avx2"), allow(dead_code))]
pub(crate) fn dir_eval_scalar(z: &[E], t: E, point: &[E]) -> E {
    let mut sum = E::ZERO;
    for (j, &a) in z.iter().enumerate() {
        let mut power = a;
        let mut value = a.pow((j + 2) as u64);
        for &s in point.iter().rev() {
            value = value * (E::ONE + s * (power - E::ONE));
            power = power * power;
        }
        sum += value * (E::ONE + t * power);
    }
    t * (E::ONE - t) * sum
}

const GRAIN: usize = 512;
#[inline]
fn reduce<const N: usize>(len: usize, kernel: impl Fn(usize, usize) -> [E; N] + Sync) -> [E; N] {
    if len <= GRAIN {
        return kernel(0, len);
    }
    (0..len.div_ceil(GRAIN))
        .into_par_iter()
        .map(|i| kernel(i * GRAIN, ((i + 1) * GRAIN).min(len)))
        .reduce(|| [E::ZERO; N], |a, b| std::array::from_fn(|i| a[i] + b[i]))
}

// The cubic coefficient does not depend on the later sample batch.
pub fn g3(x: &[E], h: &[E]) -> E {
    assert_eq!(x.len(), h.len());
    let m = x.len() / 2;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if m % 4 == 0 {
        return reduce(m, |lo, hi| [simd::g3_chunk(x, h, m, lo, hi)])[0];
    }
    g3_scalar(x, h)
}

pub(crate) fn g3_scalar(x: &[E], h: &[E]) -> E {
    let m = x.len() / 2;
    reduce(m, |lo, hi| {
        let mut a = E::ZERO;
        for i in lo..hi {
            a += (h[i + m] - h[i]) * (x[i + m] - x[i]) - h[i + m] * x[i];
        }
        [a]
    })[0]
}

// Coefficients g_0, g_2, g_4 in order. For an empty mask, omit the last
// (identically zero) entry from the transcript.
pub fn reply(x: &[E], w: &[E], h: &[E]) -> [E; 3] {
    assert_eq!(x.len(), w.len());
    assert!(h.is_empty() || h.len() == x.len());
    let m = x.len() / 2;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    if m % 4 == 0 {
        return reduce(m, |lo, hi| simd::reply_chunk(x, w, h, m, lo, hi));
    }
    reply_scalar(x, w, h)
}

pub(crate) fn reply_scalar(x: &[E], w: &[E], h: &[E]) -> [E; 3] {
    let m = x.len() / 2;
    reduce(m, |lo, hi| {
        let mut g = [E::ZERO; 3];
        for i in lo..hi {
            let dx = x[i + m] - x[i];
            let dw = w[i + m] - w[i];
            g[0] += x[i] * w[i];
            if h.is_empty() {
                g[1] += dx * dw;
            } else {
                g[1] += dx * (dw + h[i]) + x[i] * (h[i + m] - h[i]);
                g[2] -= dx * h[i + m];
            }
        }
        g
    })
}

pub fn fold(x: &mut Vec<E>, w: &mut Vec<E>, h: &[E], t: E) {
    assert_eq!(x.len(), w.len());
    assert!(h.is_empty() || h.len() == x.len());
    assert!(x.len() >= 2 && x.len().is_power_of_two());
    let m = x.len() / 2;
    let (xl, xr) = x.split_at_mut(m);
    let (wl, wr) = w.split_at_mut(m);
    let a = t * (E::ONE - t);
    let b = t * a;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    let coeffs = packed::fold_coeffs(t, a, b);
    let apply = |k: usize, l: &mut [E], r: &mut [E]| {
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        if l.len() >= 64 {
            packed::fold_chunk(l, r, &xr[k..], &wr[k..], h, k, &coeffs);
            return;
        }
        for (j, (u, v)) in l.iter_mut().zip(r).enumerate() {
            let i = k + j;
            *u += t * (xr[i] - *u);
            *v += t * (wr[i] - *v);
            if !h.is_empty() {
                *v += a * h[i] + b * h[i + m];
            }
        }
    };
    if m <= GRAIN {
        apply(0, xl, wl)
    } else {
        xl.par_chunks_mut(GRAIN)
            .zip(wl.par_chunks_mut(GRAIN))
            .enumerate()
            .for_each(|(i, (l, r))| apply(i * GRAIN, l, r));
    }
    x.truncate(m);
    w.truncate(m);
}

pub fn eq(point: &[E]) -> Vec<E> {
    let len = 1usize << point.len();
    let mut values = vec![E::ZERO; len];
    values[0] = E::ONE;
    for (k, &s) in point.iter().rev().enumerate() {
        let n = 1 << k;
        let (l, r) = values[..2 * n].split_at_mut(n);
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        if n >= 64 {
            packed::expand(l, r, s);
            continue;
        }
        let update = |(u, v): (&mut E, &mut E)| {
            *v = *u * s;
            *u -= *v;
        };
        if n >= 4096 {
            l.par_iter_mut()
                .zip(r.par_iter_mut())
                .with_min_len(GRAIN)
                .for_each(update);
        } else {
            l.iter_mut().zip(r).for_each(update);
        }
    }
    values
}

pub fn eq_eval(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ONE, |acc, (&x, &y)| {
        acc * ((E::ONE - x) + (x + x - E::ONE) * y)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::F;

    fn values(n: usize, mut seed: u64) -> Vec<E> {
        let mut coeff = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            F(
                (seed as u32) % crate::field::P,
                ((seed >> 32) as u32) % crate::field::P,
            )
        };
        (0..n).map(|_| E(coeff(), coeff(), coeff())).collect()
    }

    fn inner(x: &[E], y: &[E]) -> E {
        x.iter().zip(y).fold(E::ZERO, |v, (&a, &b)| v + a * b)
    }

    #[test]
    fn tensor_msb_and_dot() {
        for d in [0, 1, 5, 15] {
            let a = values(d, 7);
            let b = values(d, 113);
            let u = eq(&a);
            let v = eq(&b);
            assert_eq!(eq_eval(&a, &b), inner(&u, &v));
            for i in [0, 1, 5, 19, 131, 1289, u.len() - 1] {
                if i >= u.len() {
                    continue;
                }
                let mut expect = E::ONE;
                for (j, &s) in a.iter().enumerate() {
                    expect = expect
                        * if i & (1 << (d - 1 - j)) == 0 {
                            E::ONE - s
                        } else {
                            s
                        };
                }
                assert_eq!(u[i], expect);
            }
        }
    }
    #[test]
    fn direction_seed_exponents_and_terminal_value() {
        for (d, count) in [(1, 27), (6, 34), (9, 27), (12, 34), (15, 34)] {
            let mut z = values(count, 47);
            z[0] = E::ZERO;
            z[1] = E::ONE;
            z[2] = E::ZERO - E::ONE;
            z[4] = z[6];
            let n = 1usize << d;
            let m = n / 2;
            let h = direction(&z, n);
            for i in [0, 1, 29, 127, 128, 511, 512, 513, m, n - 1] {
                if i >= n {
                    continue;
                }
                let direct = z
                    .iter()
                    .enumerate()
                    .fold(E::ZERO, |a, (j, &b)| a + b.pow((i + j + 2) as u64));
                assert_eq!(h[i], direct);
            }
            let point = values(d - 1, 23);
            let t = values(1, 165)[0];
            let l = eq(&point);
            let expected = t * (E::ONE - t) * (inner(&h[..m], &l) + t * inner(&h[m..], &l));
            assert_eq!(dir_eval(&z, t, &point), expected);
        }
    }

    #[test]
    fn quartic_and_quadratic_evaluations() {
        for (n, masked) in [
            (2, true),
            (2, false),
            (64, false),
            (2048, true),
            (8192, false),
        ] {
            let x = values(n, 77);
            let w = values(n, 823);
            let h = values(if masked { n } else { 0 }, 827);
            let g3v = if masked { g3(&x, &h) } else { E::ZERO };
            let [g0, g2, g4] = reply(&x, &w, &h);
            let g1 = inner(&x, &w) - g0 - g0 - g2 - g3v - g4;
            let m = n / 2;
            let mut pts = values(4, 466);
            pts.extend_from_slice(&[E::ZERO, E::ONE]);
            for t in pts {
                let mut xx = x.clone();
                let mut ww = w.clone();
                fold(&mut xx, &mut ww, &h, t);
                let mut direct = E::ZERO;
                for i in 0..m {
                    let left = E::ONE - t;
                    let p = left * x[i] + t * x[i + m];
                    let mut q = left * w[i] + t * w[i + m];
                    if masked {
                        q += left * t * (h[i] + t * h[i + m]);
                    }
                    assert_eq!((xx[i], ww[i]), (p, q));
                    direct += p * q;
                }
                assert_eq!(direct, g0 + t * (g1 + t * (g2 + t * (g3v + t * g4))));
            }
        }
    }
}
