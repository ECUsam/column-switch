//! Expand-accumulate-accumulate applied to each low block, shared by all rows.
use super::{workers, Code, Scalar, Tape, E, F};
use std::time::Instant;

pub(super) struct Eaa {
    pub(super) k: usize,
    pub(super) degree: usize,
    pub(super) src: super::Table<u16>,
    pub(super) weight: super::Table<F>,
    pub(super) perm: super::Table<u32>,
    pub(super) diagonal: super::Table<F>,
}
fn nonzero(gen: &mut Tape) -> F {
    loop {
        let a = gen.base();
        if a != F(0) {
            return a;
        }
    }
}
fn shuffle<T>(gen: &mut Tape, x: &mut [T]) {
    for j in (1..x.len()).rev() {
        x.swap(j, gen.index(j + 1));
    }
}
impl Eaa {
    pub(super) fn new(gen: &mut Tape, k: usize, degree: usize) -> Self {
        assert!(k <= 65536 && k.is_power_of_two() && (1..=64).contains(&degree));
        let n = 8 * k;
        let mut src: Vec<u16> = (0..n * degree).map(|j| (j % k) as u16).collect();
        shuffle(gen, &mut src);
        let weight = (0..src.len()).map(|_| nonzero(gen)).collect();
        let mut perm: Vec<u32> = (0..n as u32).collect();
        shuffle(gen, &mut perm);
        let diagonal = (0..n).map(|_| nonzero(gen)).collect();
        Self {
            k,
            degree,
            src: src.into(),
            weight,
            perm: perm.into(),
            diagonal,
        }
    }
    pub(super) fn pp_bytes(&self) -> usize {
        10 * self.src.len() + 12 * self.perm.len()
    }
    #[inline(always)]
    fn first<T: Scalar, const D: usize>(&self, x: &[T], prefix: &mut [T]) {
        let mut acc = T::default();
        for ((idx, coeff), out) in self
            .src
            .chunks_exact(D)
            .zip(self.weight.chunks_exact(D))
            .zip(prefix)
        {
            let idx: &[u16; D] = idx.try_into().unwrap();
            let coeff: &[F; D] = coeff.try_into().unwrap();
            let vals: [T; D] = std::array::from_fn(|i| x[idx[i] as usize]);
            acc = acc + T::dot(&vals, coeff);
            *out = acc;
        }
    }
    fn forward<T: Scalar>(&self, x: &[T], prefix: &mut [T], out: &mut [T]) {
        assert_eq!(
            (x.len(), prefix.len(), out.len()),
            (self.k, 8 * self.k, 8 * self.k)
        );
        match self.degree {
            4 => self.first::<T, 4>(x, prefix),
            5 => self.first::<T, 5>(x, prefix),
            6 => self.first::<T, 6>(x, prefix),
            7 => self.first::<T, 7>(x, prefix),
            8 => self.first::<T, 8>(x, prefix),
            9 => self.first::<T, 9>(x, prefix),
            10 => self.first::<T, 10>(x, prefix),
            12 => self.first::<T, 12>(x, prefix),
            16 => self.first::<T, 16>(x, prefix),
            d => {
                let mut acc = T::default();
                for ((idx, coeff), s) in self
                    .src
                    .chunks_exact(d)
                    .zip(self.weight.chunks_exact(d))
                    .zip(prefix.iter_mut())
                {
                    for (&i, &w) in idx.iter().zip(coeff) {
                        acc = acc.madd(x[i as usize], w);
                    }
                    *s = acc;
                }
            }
        }
        let mut acc = T::default();
        for ((&j, &w), s) in self.perm.iter().zip(self.diagonal.iter()).zip(out) {
            acc = acc.madd(prefix[j as usize], w);
            *s = acc;
        }
    }
    pub(super) fn encode<T: Scalar + Send + Sync>(
        &self,
        code: &Code,
        x: &[T],
        times: &mut [f64; 4],
    ) -> Vec<u8> {
        let t = Instant::now();
        let (n, rows) = (code.n(), code.rows());
        assert_eq!(x.len(), code.d * rows);
        let tile = rows.min(8);
        let mut buf = vec![T::default(); tile * n];
        let mut bytes = vec![0u8; n * rows * T::SIZE];
        times[0] += 1000. * t.elapsed().as_secs_f64();
        for (part, input) in x.chunks_exact(tile * code.d).enumerate() {
            let t = Instant::now();
            workers::divide(&mut buf, n, 1, |start, dst| {
                let mut tmp = vec![T::default(); 8 * self.k];
                for (m, r) in input[start * code.d..]
                    .chunks_exact(self.k)
                    .zip(dst.chunks_exact_mut(8 * self.k))
                {
                    self.forward(m, &mut tmp, r);
                }
            });
            times[1] += 1000. * t.elapsed().as_secs_f64();
            let t = Instant::now();
            if !code.slopes.is_empty() {
                workers::divide(&mut buf, n, 1, |_, dst| {
                    for r in dst.chunks_exact_mut(n) {
                        for s in &code.slopes {
                            for p in r.chunks_exact_mut(2 * s.len()) {
                                let (a, b) = p.split_at_mut(s.len());
                                for ((x, y), &w) in a.iter_mut().zip(b).zip(s.iter()) {
                                    *x = x.madd(*y, w);
                                    *y = *x + *y;
                                }
                            }
                        }
                    }
                });
            }
            times[2] += 1000. * t.elapsed().as_secs_f64();
            let t = Instant::now();
            let off = part * tile * T::SIZE;
            workers::divide(&mut bytes, rows * T::SIZE, 4096, |start, dst| {
                for (j, col) in dst.chunks_exact_mut(rows * T::SIZE).enumerate() {
                    for (r, slot) in col[off..off + tile * T::SIZE]
                        .chunks_exact_mut(T::SIZE)
                        .enumerate()
                    {
                        buf[r * n + j + start].store_at(slot)
                    }
                }
            });
            times[3] += 1000. * t.elapsed().as_secs_f64();
        }
        bytes
    }
    pub(super) fn adjoint(
        &self,
        slopes: &[super::Table<F>],
        idx: &[usize],
        eta: &[E],
        dst: &mut [E],
        parallel: bool,
    ) {
        let n = 8 * self.k;
        let blocks = 1usize << slopes.len();
        assert_eq!(dst.len(), blocks * self.k);
        assert_eq!(idx.len(), eta.len());
        // Visit only the queried upper paths. The coefficient tensor of
        // the upper levels is shared across all k local message entries.
        let mut query = Vec::with_capacity(idx.len());
        let mut coeff = vec![E::ZERO; blocks * idx.len()];
        for ((&pos, &z), v) in idx.iter().zip(eta).zip(coeff.chunks_exact_mut(blocks)) {
            let mut j = pos;
            let mut stride = blocks;
            v[0] = z;
            for s in slopes.iter().rev() {
                let hi = j >= s.len();
                if hi {
                    j -= s.len();
                }
                let a = if hi { s[j] + F::ONE } else { s[j] };
                for off in (0..blocks).step_by(stride) {
                    v[off + stride / 2] = v[off] * a;
                }
                stride /= 2;
            }
            query.push(j);
        }
        let split = if parallel { 1 } else { usize::MAX };
        workers::divide(dst, self.k, split, |start, sub| {
            let mut tmp = vec![E::ZERO; n];
            let mut chunk = vec![E::ZERO; n];
            for (block, part) in sub.chunks_exact_mut(self.k).enumerate() {
                chunk.fill(E::ZERO);
                for (&j, v) in query.iter().zip(coeff.chunks_exact(blocks)) {
                    chunk[j] += v[start + block];
                }
                let mut acc = E::ZERO;
                for ((&v, &idx), &a) in chunk
                    .iter()
                    .zip(self.perm.iter())
                    .zip(self.diagonal.iter())
                    .rev()
                {
                    acc += v;
                    tmp[idx as usize] = acc * a;
                }
                let mut acc = E::ZERO;
                for ((&v, idx), coeff) in tmp
                    .iter()
                    .zip(self.src.chunks_exact(self.degree))
                    .zip(self.weight.chunks_exact(self.degree))
                    .rev()
                {
                    acc += v;
                    if acc != E::ZERO {
                        for (&i, &a) in idx.iter().zip(coeff) {
                            let val = &mut part[i as usize];
                            *val = val.madd(acc, a);
                        }
                    }
                }
            }
        });
    }
    pub(super) fn terminal(&self, code: &Code, done: &[E], terms: &[(usize, E)]) -> E {
        // The same local EAA code is used in every low block.
        let levels = (code.d / self.k).ilog2() as usize;
        let (upper, low) = done.split_at(levels);
        assert_eq!(1usize << low.len(), self.k);
        let mut eq = vec![E::ZERO; self.k];
        eq[0] = E::ONE;
        for (i, &r) in low.iter().rev().enumerate() {
            let (left, right) = eq.split_at_mut(1 << i);
            for (a, b) in left.iter_mut().zip(right) {
                *b = *a * r;
                *a = *a - *b;
            }
        }
        let mut tmp = vec![E::ZERO; 8 * self.k];
        let mut out = vec![E::ZERO; 8 * self.k];
        self.forward(&eq, &mut tmp, &mut out);
        let mut total = E::ZERO;
        for &(mut j, mut z) in terms {
            for (l, &r) in (0..levels).rev().zip(upper) {
                let len = (code.b * self.k) << l;
                let hi = j >= len;
                if hi {
                    j -= len;
                }
                let slope = match &code.access {
                    Some(a) => a.head_slope(len, j),
                    None => code.slopes[l][j],
                };
                let delta = if hi { slope } else { slope - F::ONE };
                z = z * E::ONE.madd(r, delta);
            }
            total += z * out[j];
        }
        total
    }
}

#[cfg(test)]
mod tests {
    use super::super::Kind;
    use super::*;
    // Straight-line reference. Build each weighted sum and each prefix separately.
    fn direct(code: &Code, x: &[E]) -> Vec<E> {
        let a = code.eaa.as_ref().unwrap();
        let mut out = Vec::new();
        for chunk in x.chunks_exact(a.k) {
            let mut s = vec![E::ZERO; 8 * a.k];
            for (j, &i) in a.src.iter().enumerate() {
                s[j / a.degree] += chunk[i as usize] * a.weight[j];
            }
            for j in 1..s.len() {
                let prev = s[j - 1];
                s[j] += prev;
            }
            let mut y = E::ZERO;
            for j in 0..s.len() {
                y += s[a.perm[j] as usize] * a.diagonal[j];
                out.push(y);
            }
        }
        for layer in &code.slopes {
            let l = layer.len();
            for pair in out.chunks_exact_mut(2 * l) {
                for j in 0..l {
                    let (x, y) = (pair[j], pair[j + l]);
                    pair[j] = x + y * layer[j];
                    pair[j + l] = x + y * (layer[j] + F::ONE);
                }
            }
        }
        out
    }
    #[test]
    fn eaa_blocks_adjoint_and_contraction() {
        let mut gen = Tape::new(b"EAA-cross-check-v1");
        for degree in [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 35] {
            for base in [4usize, 16, 32] {
                let a = Eaa::new(&mut gen, base, degree);
                let mut counts = vec![0; base];
                for &j in a.src.iter() {
                    counts[j as usize] += 1;
                }
                assert!(counts.iter().all(|&c| c == 8 * degree));
                assert!(a.weight.iter().chain(a.diagonal.iter()).all(|&w| w != F(0)));
                let mut sorted = a.perm.to_vec();
                sorted.sort_unstable();
                assert!(sorted.iter().copied().eq(0..8 * base as u32));
                let d = 32;
                let n = 8 * d;
                let mut l = 8 * base;
                let mut slopes = Vec::new();
                while l < n {
                    slopes.push((0..l).map(|_| gen.base()).collect());
                    l *= 2;
                }
                let code = Code {
                    access: None,
                    c: 2,
                    d,
                    b: 8,
                    count: 4,
                    kind: Kind::R32p,
                    seeds: Vec::new(),
                    slopes,
                    mix: None,
                    eaa: Some(a),
                };
                assert_eq!(
                    code.pp_bytes(),
                    8 * (n - 8 * base) + 8 * base * (10 * degree + 12)
                );
                let x = gen.vector(d * code.rows());
                let raw = code.encode(&x);
                let mut data = &raw[..];
                let expected = x
                    .chunks_exact(d)
                    .map(|m| direct(&code, m))
                    .collect::<Vec<_>>();
                for j in 0..n {
                    for r in &expected {
                        assert_eq!(E::take(&mut data), Some(r[j]));
                    }
                }
                assert!(data.is_empty());
                let idx = [0, n - 1, n / 2, 0, 17];
                let eta = gen.vector(idx.len());
                let mut adj = vec![E::ONE; d];
                assert!(code.mixed_adjoint(&idx, &eta, &mut adj));
                let scalar = |a: &[E]| {
                    idx.iter()
                        .zip(&eta)
                        .fold(E::ZERO, |v, (&j, &w)| v + a[j] * w)
                };
                for (m, y) in x.chunks_exact(d).zip(&expected) {
                    let lhs = m
                        .iter()
                        .zip(&adj)
                        .fold(E::ZERO, |v, (&a, &w)| v + a * (w - E::ONE));
                    assert_eq!(lhs, scalar(y));
                }
                for r in [gen.vector(5), vec![E::ZERO; 5], vec![E::ONE; 5]] {
                    let eq = (0..d)
                        .map(|j| {
                            r.iter().enumerate().fold(E::ONE, |a, (i, &b)| {
                                a * if j & (16 >> i) != 0 { b } else { E::ONE - b }
                            })
                        })
                        .collect::<Vec<_>>();
                    let terms = idx
                        .iter()
                        .copied()
                        .zip(eta.iter().copied())
                        .collect::<Vec<_>>();
                    assert_eq!(
                        code.terminal_columns(&r, &terms),
                        Some(scalar(&direct(&code, &eq)))
                    );
                }
            }
        }
    }
}
