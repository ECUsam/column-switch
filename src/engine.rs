//! Same code acts on F or E-valued rows. Generator rows are stored in factored form.
use crate::field::{Scalar, E, F, P};
use crate::merkle::Hash;
use sha3::{Digest, Sha3_256};
use spongefish::{DefaultHash, DuplexSpongeInit, DuplexSpongeInterface};
mod eaa;
mod image;
mod indexed;
use image::Source;
use indexed::Access;
type Table<T> = std::borrow::Cow<'static, [T]>;
mod split;
use eaa::Eaa;
pub(crate) mod workers;

#[derive(Clone)]
pub struct Tape(DefaultHash);
impl Tape {
    pub fn new(label: &[u8]) -> Self {
        Self(DefaultHash::init(&Sha3_256::digest(label).into()))
    }
    pub fn absorb(&mut self, tag: u8, data: &[u8]) {
        self.0
            .absorb(&[tag])
            .absorb(&(data.len() as u64).to_le_bytes())
            .absorb(data);
    }
    pub fn challenge32(&mut self) -> [u8; 32] {
        self.0.squeeze_array()
    }
    fn word(&mut self) -> u64 {
        u64::from_le_bytes(self.0.squeeze_array())
    }
    fn squeeze_into(&mut self, out: &mut [u8]) {
        self.0.squeeze(out);
    }
    pub fn base(&mut self) -> F {
        loop {
            let x = self.word();
            if x < P {
                return F(x);
            }
        }
    }
    pub fn ext(&mut self) -> E {
        E(self.base(), self.base(), self.base())
    }
    pub fn vector(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.ext()).collect()
    }
    pub fn index(&mut self, n: usize) -> usize {
        let m = n as u64;
        let threshold = m.wrapping_neg() % m;
        loop {
            let x = self.word();
            if x >= threshold {
                return (x % m) as usize;
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Kind {
    R32,
    R32p,
    R16,
    R16p,
    V16,
    Pair8,
    Pair8p,
}
impl Kind {
    fn dim(self) -> usize {
        match self {
            Self::R32 | Self::R32p => 32,
            Self::Pair8 | Self::Pair8p => 8,
            _ => 16,
        }
    }
    fn paired(self) -> bool {
        matches!(self, Self::Pair8p | Self::R32p | Self::R16p)
    }
}
pub struct Code {
    pub c: usize,
    pub d: usize,
    pub b: usize,
    pub count: usize,
    kind: Kind,
    seeds: Vec<F>,
    slopes: Vec<Table<F>>,
    mix: Option<Mix>,
    eaa: Option<Eaa>,
    access: Option<Access>,
}

// A mixed output row is a combination of independent mother-row draws.
// Indices and coefficients occupy separate arrays so no padding is charged.
struct Mix {
    width: usize,
    base: usize,
    indices: Table<u32>,
    coeff: Table<F>,
}
impl Mix {
    fn head(gen: &mut Tape, n: usize, width: usize) -> Self {
        assert!(n <= u32::MAX as usize);
        Self {
            width,
            base: 32,
            indices: (0..n * width).map(|_| gen.index(n) as u32).collect(),
            coeff: (0..n * width).map(|_| gen.base()).collect(),
        }
    }
}
fn tail_spec(b: usize, d: usize) -> Option<(usize, usize)> {
    // (mixing width, mother seed dimension)
    match (b, d) {
        (8, 4096) => Some((36, 4)),
        (32, 512) => Some((30, 4)),
        (128, 64) => Some((26, 4)),
        (32, 2048) => Some((30, 4)),
        (128, 128) => Some((25, 4)),
        _ => None,
    }
}
// The lg=22 experiment scales the four data blocks by four. Its widths
// are performance settings, not a new finite-length security certificate.
fn bench_tail_spec(lg: usize, b: usize, d: usize) -> Option<(usize, usize)> {
    match (lg, b, d) {
        (20, _, _) => tail_spec(b, d),
        (22, 8, 16384) => Some((36, 4)),
        (22, 32, 2048) => Some((30, 4)),
        (22, 128, 256) => Some((26, 4)),
        _ => None,
    }
}
pub struct Public {
    pub wire: u8,
    pub short_last: bool,
    pub two: bool,
    pub one_gate: u64,
    pub mle_anchor: bool,
    pub stages: Vec<Code>,
    pub late: bool,
    pub ood: usize,
    pub tags: usize,
    pub switch_ood: usize,
    pub id: Hash,
    pub lg: usize,
    pub compact: bool,
    pub gates: Vec<u64>,
}
impl Public {
    #[cfg(test)]
    pub fn new(
        lg: usize,
        plan: &[(usize, usize, usize)],
        ood: usize,
        tags: usize,
        seed: u64,
    ) -> Self {
        Self::with_kind(lg, plan, ood, tags, seed, Kind::R32, false)
    }
    #[cfg(test)]
    pub fn with_kind(
        lg: usize,
        plan: &[(usize, usize, usize)],
        ood: usize,
        tags: usize,
        seed: u64,
        kind: Kind,
        compact: bool,
    ) -> Self {
        Self::with_switch_ood(lg, plan, ood, tags, seed, kind, compact, 1)
    }
    #[cfg(test)]
    pub fn with_switch_ood(
        lg: usize,
        plan: &[(usize, usize, usize)],
        ood: usize,
        tags: usize,
        seed: u64,
        kind: Kind,
        compact: bool,
        switch_ood: usize,
    ) -> Self {
        let width: usize = std::env::var("COL_HEAD_D")
            .unwrap_or_else(|_| "0".into())
            .parse()
            .expect("COL_HEAD_D must be 0, 14, 32 or 74");
        Self::with_head(lg, plan, ood, tags, seed, kind, compact, switch_ood, width)
    }

    #[cfg(test)]
    pub(crate) fn with_head(
        lg: usize,
        plan: &[(usize, usize, usize)],
        ood: usize,
        tags: usize,
        seed: u64,
        kind: Kind,
        compact: bool,
        switch_ood: usize,
        width: usize,
    ) -> Self {
        Self::configured(
            lg, plan, ood, tags, seed, kind, compact, switch_ood, width, None,
        )
    }
    pub(crate) fn configured(
        lg: usize,
        plan: &[(usize, usize, usize)],
        ood: usize,
        tags: usize,
        seed: u64,
        kind: Kind,
        compact: bool,
        switch_ood: usize,
        width: usize,
        eaa_spec: Option<(usize, usize)>,
    ) -> Self {
        assert!(matches!(switch_ood, 1 | 2));
        let mut settings =
            format!("Column-v2/Goldilocks-cubic-2/CST2/{lg}/{plan:?}/{ood}/{tags}/{seed}");
        if kind != Kind::R32 {
            settings.push_str(&format!("/{kind:?}"));
        }
        if compact {
            settings.push_str("/NoAuxBytes");
        }
        // Both commit and open absorb the ID before the first challenge.
        if switch_ood == 2 {
            settings.push_str("/SwitchOOD-v2/2");
        }
        if crate::merkle::b3() {
            settings.push_str("/blake3-tree-v1");
        }
        let two = matches!(
            (lg, plan),
            (20, [(5, 8 | 4, _), (4, 8, _), (3, 32, _), (3, 128, _)])
                | (11, [(3, 5, _), (3, 7, _)])
        );
        if two {
            assert_eq!((tags, ood, switch_ood), (1, 4, 1));
            settings.push_str("/r2-first/power-v1");
        }
        if width != 0 {
            assert_eq!((lg, kind, two), (20, Kind::R32p, false));
            assert!(matches!(
                (width, plan.first()),
                (14 | 32, Some((5, 8, _))) | (74, Some((5, 4, _)))
            ));
            settings.push_str(&format!("/head-iid-v1/{width}/32"));
        }
        if lg == 22 {
            settings.push_str("/scaled-tail-perf-v1");
        }
        let mut gen = Tape::new(b"column-benchmark/setup-v1");
        gen.absorb(1, &seed.to_le_bytes());
        if let Some((k, degree)) = eaa_spec {
            assert_eq!(
                (lg, kind, two, width, compact, switch_ood),
                (20, Kind::R32p, false, 0, true, 1)
            );
            assert!(matches!(
                plan,
                [(5, 8, _), (3, 8, _), (3, 32, _), (3, 128, _)]
            ));
            assert!(k.is_power_of_two() && k <= 32768 && degree > 0 && degree <= 64);
            settings.push_str(&format!("/EAA-FqStar-v1/{k}/{degree}"));
            gen.absorb(2, settings.as_bytes());
        }
        let mut source = Source::new(gen, crate::compiled_parameters(&settings));
        let mut size: usize = 1 << lg;
        let mut stages = vec![];
        for &(c, b, count) in plan {
            let d = size >> c;
            assert!(d >= 32 && d.is_power_of_two() && count > 0 && c <= 5 && b >= 2);
            if let Some((width, base)) = bench_tail_spec(lg, b, d).filter(|_| !stages.is_empty()) {
                assert_eq!(kind, Kind::R32p);
                settings.push_str(&format!("/tail-v1/{}/{width}/{base}", stages.len()));
                let n = b * d;
                let mut slopes = vec![];
                let mut len = b * base;
                while len < n {
                    slopes.push(source.bases(len));
                    len *= 2;
                }
                let indices = source.indices(n, n * width);
                let coeff = source.bases(n * width);
                stages.push(Code {
                    access: None,
                    c,
                    eaa: None,
                    d,
                    b,
                    count,
                    kind,
                    seeds: vec![],
                    slopes,
                    mix: Some(Mix {
                        width,
                        base,
                        indices,
                        coeff,
                    }),
                });
                size = d;
                continue;
            }
            let eaa = eaa_spec
                .filter(|_| stages.is_empty())
                .map(|(k, deg)| source.eaa(k, deg));
            let k = eaa.as_ref().map_or_else(|| kind.dim(), |m| m.k);
            let random =
                eaa.is_none() && matches!(kind, Kind::R32 | Kind::R16 | Kind::R32p | Kind::R16p);
            let seeds = if random {
                (0..k * b * k.ilog2() as usize)
                    .map(|_| source.live().base())
                    .collect()
            } else {
                vec![]
            };
            assert!(((16 * b) as u64) < P);
            let mut slopes = vec![];
            // Pair8 and Pair8p both start with a deterministic 16-dimensional MDS stage.
            let mut len = b * if eaa.is_some() { k } else { k.max(16) };
            while len < b * d {
                let terms = if kind.paired() { len } else { len * 2 };
                slopes.push(source.bases(terms));
                len *= 2;
            }
            // Generate the full unmodified mother before drawing head terms.
            // Sampling is with replacement. A zero coefficient or duplicate
            // index must neither be rejected nor change the stream position.
            let mix = if stages.is_empty() && width != 0 {
                Some(Mix::head(source.live(), b * d, width))
            } else {
                None
            };
            stages.push(Code {
                access: None,
                c,
                eaa,
                d,
                b,
                count,
                kind,
                seeds,
                slopes,
                mix,
            });
            size = if two && stages.len() == 1 { 2 * d } else { d }
        }
        source.finish();
        assert!(matches!(size, 32 | 64 | 128) || (lg == 22 && size == 256));
        let id = Sha3_256::digest(settings.as_bytes()).into();
        Self {
            stages,
            wire: 0,
            short_last: false,
            two,
            one_gate: 0,
            mle_anchor: false,
            late: false,
            ood,
            tags,
            switch_ood,
            id,
            lg,
            compact,
            gates: vec![0; plan.len()],
        }
    }
    pub fn single(mut self, h: u64) -> Self {
        assert!(!self.two && h > 0 && self.tags == 1 && self.compact);
        self.one_gate = h;
        self.id = Sha3_256::new()
            .chain_update(b"single-cubic-v1")
            .chain_update(h.to_le_bytes())
            .chain_update(self.id)
            .finalize()
            .into();
        self
    }
    pub fn anchored(mut self) -> Self {
        assert!(!self.two && self.one_gate == 0 && self.tags == 1 && self.compact && self.late);
        self.mle_anchor = true;
        self.id = Sha3_256::new()
            .chain_update(b"single-cubic/mle-anchor/differences-v1")
            .chain_update(self.id)
            .finalize()
            .into();
        self
    }
    // Wire 1 is a lossless serialization of the existing tape. Wire 2 is
    // a different interaction and must commit to its own protocol ID.
    pub fn wire(mut self, wire: u8) -> Self {
        assert!(
            self.mle_anchor
                && self.compact
                && self.late
                && self.ood == 4
                && self.switch_ood == 1
                && self.wire == 0
                && wire <= 4
        );
        let max_c = if self.lg == 20
            && self.stages.len() == 3
            && self.stages[1].c == 4
            && self.stages[2].c == 4
        {
            4
        } else {
            3
        };
        assert!(self.stages.iter().skip(1).all(|x| x.c >= 1 && x.c <= max_c));
        self.wire = wire;
        if wire == 4 {
            assert!(self.stages.iter().rev().skip(1).all(|st| st.count >= 28));
            self.id = Sha3_256::new()
                .chain_update(b"Column/anchor/422/27-powers/delayed-28/v1")
                .chain_update(self.id)
                .finalize()
                .into();
        }
        if wire == 3 {
            self.id = Sha3_256::new()
                .chain_update(if full_probe() {
                    &b"Column/anchor/quartic/29x4/v1"[..]
                } else {
                    &b"Column/anchor/quartic/bivariate29/v1"[..]
                })
                .chain_update(self.id)
                .finalize()
                .into();
        }
        if wire == 2 {
            self.id = Sha3_256::new()
                .chain_update(b"Column/anchor/persistent-mle/5/v1")
                .chain_update(self.id)
                .finalize()
                .into();
        }
        self
    }
    pub fn one_row(&self) -> bool {
        self.mle_anchor || self.one_gate != 0
    }
    pub fn terminal_sc(mut self) -> Self {
        self.late = true;
        self.id = Sha3_256::new()
            .chain_update(b"late-sc/v1")
            .chain_update(self.id)
            .finalize()
            .into();
        self
    }
    // Zero is reserved for disabled (no challenge, no bytes).
    pub fn gated(mut self, thresholds: &[u64]) -> Self {
        assert!(self.compact && self.gates.len() == thresholds.len());
        assert!(thresholds.iter().all(|&h| h > 0));
        let mut d = Sha3_256::new()
            .chain_update(b"CST2/gates/SHA256-64")
            .chain_update(self.id);
        for h in thresholds {
            d.update(h.to_le_bytes())
        }
        self.id = d.finalize().into();
        self.gates.copy_from_slice(thresholds);
        self
    }
}
pub fn product<T: Scalar>(pref: T, factors: &[[F; 2]]) -> Vec<T> {
    let mut r = Vec::with_capacity(1 << factors.len());
    r.push(pref);
    for &[a, b] in factors.iter().rev() {
        debug_assert_eq!(a, F::ONE);
        for i in 0..r.len() {
            r.push(r[i] * b);
        }
    }
    r
}
pub(crate) fn full_probe() -> bool {
    static MODE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *MODE.get_or_init(|| std::env::var("COL_FULL_PROBE").as_deref() == Ok("1"))
}
// Shared terminal evaluation for the original four-dimensional paired mother code.
// Only queried gates are evaluated. No proof or challenge changes.
impl Code {
    pub fn terminal_columns(&self, done: &[E], terms: &[(usize, E)]) -> Option<E> {
        if let Some(a) = &self.eaa {
            return Some(a.terminal(self, done, terms));
        }
        // The split kernels below are specialized to a four-dimensional MDS seed.
        if self.mix.as_ref().is_some_and(|m| m.base == 32) {
            if done.len() != self.d.ilog2() as usize {
                return None;
            }
            // The 32*b leaf factors recur across all queries. Evaluate each
            // seed once without allocating a cache the size of the head.
            let (upper, lower) = done.split_at(self.slopes.len());
            let seed: Vec<E> = self
                .seeds
                .chunks_exact(5)
                .map(|row| {
                    lower
                        .iter()
                        .zip(row)
                        .fold(E::ONE, |v, (&a, &s)| v * E::ONE.madd(a, s - F::ONE))
                })
                .collect();
            let mut total = E::ZERO;
            for &(j, z) in terms {
                let mut row = E::ZERO;
                self.terms(j, |mut mother, c| {
                    let mut v = E::ONE;
                    for (s, &a) in self.slopes.iter().rev().zip(upper) {
                        let hi = mother >= s.len();
                        if hi {
                            mother -= s.len();
                        }
                        let delta = if hi { s[mother] } else { s[mother] - F::ONE };
                        v = v * E::ONE.madd(a, delta);
                    }
                    row = row.madd(v * seed[mother], c);
                });
                total += z * row;
            }
            return Some(total);
        }
        if self.access.is_some() {
            return self.split_four(done, terms);
        }
        static MODE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        match *MODE.get_or_init(|| {
            std::env::var("COL_SPLIT")
                .unwrap_or_else(|_| "2".into())
                .parse()
                .unwrap()
        }) {
            0 => self.terminal_columns_inner::<true>(done, terms),
            1 => self.split::<1>(done, terms),
            2 => self.split::<2>(done, terms),
            3 => self.split::<3>(done, terms),
            4 => self.split_four(done, terms),
            _ => panic!("invalid split"),
        }
    }

    fn terminal_columns_prior(&self, done: &[E], terms: &[(usize, E)]) -> Option<E> {
        self.terminal_columns_inner::<false>(done, terms)
    }

    fn terminal_columns_inner<const AGG: bool>(
        &self,
        done: &[E],
        terms: &[(usize, E)],
    ) -> Option<E> {
        if self.access.is_some() {
            return None;
        }
        let m = self.mix.as_ref()?;
        const MAX_WIDTH: usize = 36;
        if AGG && m.width > MAX_WIDTH {
            return self.terminal_columns_prior(done, terms);
        }
        if m.base != 4
            || !self.kind.paired()
            || !self.b.is_power_of_two()
            // Bound scratch by the number of touched mother terms. Sparse
            // instances fall back to the original, independent evaluator.
            || self.n() > 32 * terms.len() * m.width
            || self.slopes.is_empty()
            || done.len() != self.slopes.len() + 2
        {
            return None;
        }
        let levels = self.slopes.len();
        let base = 4 * self.b;
        debug_assert_eq!(self.n(), base << levels);
        let first = done[levels];
        let second = done[levels + 1];
        let mut seeds = Vec::with_capacity(base);
        for i in 0..base {
            let (u, t) = self.mds_params(i);
            seeds.push(E::ONE.madd(first, u - F::ONE) * E::ONE.madd(second, t - F::ONE));
        }
        // A node at level l is addressed by the low log2(2 * len) bits,
        // where len = base << l. Cache both children of the same gate
        // together, but evaluate the final (sparsely read) level directly.
        let mut cache = vec![[E::ZERO; 2]; self.n() / 2];
        let mut answer = E::ZERO;
        let top = self.slopes.last().unwrap();
        // For one sampled row all its mother terms share the final challenge.
        // Accumulate sum(c*x) + done[0] * sum((c*diff)*x), where x is the
        // cached parent.  Only base-field coefficients enter the two dots.
        let mut parents = [E::ZERO; MAX_WIDTH];
        let mut weighted = [F(0); MAX_WIDTH];
        for &(j, z) in terms {
            let left = j * m.width;
            let mut acc = E::ZERO;
            let coeff = &m.coeff[left..left + m.width];
            for (i, (&key, &mult)) in m.indices[left..left + m.width]
                .iter()
                .zip(coeff)
                .enumerate()
            {
                let key = key as usize;
                let mut len = top.len();
                // A zero sentinel can only cause redundant evaluation, even
                // at challenges where an internal product is exactly zero.
                let mut val = loop {
                    if len == base {
                        break seeds[key & (base - 1)];
                    }
                    let half = len / 2;
                    let pos = half + (key & (half - 1));
                    let x = cache[pos][usize::from(key & half != 0)];
                    if x != E::ZERO {
                        break x;
                    }
                    len = half;
                };
                while len < top.len() {
                    let level = (len.trailing_zeros() - base.trailing_zeros()) as usize;
                    let p = key & (len - 1);
                    let slope = self.slopes[level][p];
                    let delta = val * done[levels - 1 - level];
                    let lo = val.madd(delta, slope - F::ONE);
                    let hi = lo + delta;
                    cache[len + p] = [lo, hi];
                    val = if key & len == 0 { lo } else { hi };
                    len *= 2;
                }
                let s = top[key & (len - 1)];
                let diff = if key & len == 0 { s - F::ONE } else { s };
                if AGG {
                    parents[i] = val;
                    weighted[i] = mult * diff;
                } else {
                    let v = val.madd(val * done[0], diff);
                    acc = acc.madd(v, mult);
                }
            }
            if AGG {
                let mut slope = E::ZERO;
                // Scalar::dot takes at most 32 entries. Include the last four
                // coefficients for the width-36 tail.
                for (block, xs) in parents[..m.width].chunks(32).enumerate() {
                    let off = block * 32;
                    acc += E::dot(xs, &coeff[off..off + xs.len()]);
                    slope += E::dot(xs, &weighted[off..off + xs.len()]);
                }
                acc += done[0] * slope;
            }
            answer += z * acc;
        }
        Some(answer)
    }
}
impl Code {
    pub fn rows(&self) -> usize {
        1 << self.c
    }
    pub fn eaa_serial_adjoint(&self, idx: &[usize], eta: &[E], dst: &mut [E]) {
        self.eaa
            .as_ref()
            .unwrap()
            .adjoint(&self.slopes, idx, eta, dst, false);
    }
    pub fn uses_eaa(&self) -> bool {
        self.eaa.is_some()
    }
    pub fn n(&self) -> usize {
        self.d * self.b
    }
    // Compute D^T A^T v, leaving the original tensor path in use on pure stages.
    pub fn mixed_adjoint(&self, idx: &[usize], eta: &[E], dst: &mut [E]) -> bool {
        if let Some(a) = &self.eaa {
            a.adjoint(&self.slopes, idx, eta, dst, true);
            return true;
        }
        if self.mix.is_none() {
            return false;
        }
        let mut w = vec![E::ZERO; self.n()];
        assert_eq!(eta.len(), idx.len());
        for (&j, &z) in idx.iter().zip(eta) {
            self.terms(j, |r, c| w[r] = w[r].madd(z, c));
        }
        for s in self.slopes.iter().rev() {
            for chunk in w.chunks_exact_mut(2 * s.len()) {
                let (a, b) = chunk.split_at_mut(s.len());
                for ((x, y), &t) in a.iter_mut().zip(b).zip(s.iter()) {
                    *x += *y;
                    *y = y.madd(*x, t);
                }
            }
        }
        assert_eq!(dst.len(), self.d);
        if self.mix.as_ref().unwrap().base == 32 {
            let mat = self.seed_basis::<32>();
            for (v, p) in w.chunks_exact(32 * self.b).zip(dst.chunks_exact_mut(32)) {
                for (&a, row) in v.iter().zip(&mat) {
                    if a != E::ZERO {
                        for (target, &coef) in p.iter_mut().zip(row) {
                            *target = target.madd(a, coef);
                        }
                    }
                }
            }
            return true;
        }
        for (v, p) in w.chunks_exact(4 * self.b).zip(dst.chunks_exact_mut(4)) {
            for (i, &a) in v.iter().enumerate() {
                if a == E::ZERO {
                    continue;
                }
                let (u, t) = self.mds_params(i);
                p[0] += a;
                p[1] = p[1].madd(a, t);
                let b = a * u;
                p[2] += b;
                p[3] = p[3].madd(b, t);
            }
        }
        true
    }
    pub fn pp_bytes(&self) -> usize {
        8 * (self.seeds.len() + self.slopes.iter().map(|s| s.len()).sum::<usize>())
            + self.eaa.as_ref().map_or(0, Eaa::pp_bytes)
            + self
                .mix
                .as_ref()
                .map_or(0, |a| 4 * a.indices.len() + 8 * a.coeff.len())
    }
    // The tensor returned by visit/factors belongs to the mother encoder.
    // An unmodified CST2 output row has a single term with coefficient one.
    #[inline]
    pub fn terms(&self, j: usize, mut push: impl FnMut(usize, F)) {
        assert!(self.eaa.is_none(), "EAA needs its dedicated contraction");
        if let Some(a) = &self.mix {
            let mut tmp = ([0u32; 36], [F(0); 36]);
            let (keys, weights) = self.row_data(a, j, &mut tmp);
            for (&idx, &w) in keys.iter().zip(weights) {
                push(idx as usize, w);
            }
        } else {
            push(j, F::ONE);
        }
    }
    fn mds_params(&self, j: usize) -> (F, F) {
        const INV521: F = F(11_613_305_287_462_540_609);
        let t = F((j % (2 * self.b)) as u64);
        let u = t * t * INV521 + F((j / (2 * self.b)) as u64);
        (u, t)
    }
    fn seed_factors(&self, j: usize, mut push: impl FnMut(F)) {
        let k = self.kind.dim();
        let l = k.ilog2() as usize;
        if !self.seeds.is_empty() {
            for &f in &self.seeds[j * l..(j + 1) * l] {
                push(f);
            }
        } else {
            let mut x = F((j + 1) as u64);
            if k == 8 {
                x = x * x;
            }
            let mut v = [F::ONE; 4];
            v[l - 1] = x;
            for i in (1..l).rev() {
                v[i - 1] = v[i] * v[i];
            }
            for &a in &v[..l] {
                push(a);
            }
        }
    }
    pub fn visit(&self, mut j: usize, mut push: impl FnMut(F)) {
        assert!(self.eaa.is_none(), "EAA needs its dedicated contraction");
        for s in self.slopes.iter().rev() {
            if self.kind.paired() {
                let hi = j >= s.len();
                if hi {
                    j -= s.len();
                }
                push(if hi { s[j] + F::ONE } else { s[j] });
            } else {
                push(s[j]);
                if j >= s.len() / 2 {
                    j -= s.len() / 2;
                }
            }
        }
        if let Some(a) = &self.mix {
            if a.base == 4 {
                let (u, t) = self.mds_params(j);
                push(u);
                push(t);
            } else if a.base == 32 {
                self.seed_factors(j, push);
            }
            return;
        }
        if self.kind.dim() == 8 {
            let neg = j >= 8 * self.b;
            if neg {
                j -= 8 * self.b;
            }
            let y = F((j + 1) as u64);
            push(if neg { F(0) - y } else { y });
        }
        self.seed_factors(j, push)
    }
    pub fn factors(&self, j: usize) -> Vec<[F; 2]> {
        let mut v = Vec::with_capacity(self.d.ilog2() as usize);
        self.visit(j, |u| v.push([F::ONE, u]));
        v
    }
    #[cfg(test)]
    pub fn encode<T: Scalar + Send + Sync + std::ops::Sub<Output = T>>(&self, x: &[T]) -> Vec<u8> {
        self.encode_times(x, &mut [0.; 4])
    }
    pub fn encode_times<T: Scalar + Send + Sync + std::ops::Sub<Output = T>>(
        &self,
        x: &[T],
        times: &mut [f64; 4],
    ) -> Vec<u8> {
        if let Some(a) = &self.eaa {
            return a.encode(self, x, times);
        }
        if let Some(a) = &self.mix {
            return match self.rows() {
                4 => self.mixed::<T, 4>(x, times, a),
                8 => self.mixed::<T, 8>(x, times, a),
                16 => self.mixed::<T, 16>(x, times, a),
                32 => self.mixed::<T, 32>(x, times, a),
                _ => panic!("unsupported interleaving in a mixed stage"),
            };
        }
        match self.kind.dim() {
            32 => self.tile::<T, 32>(x, times),
            16 => self.tile::<T, 16>(x, times),
            8 => self.tile::<T, 8>(x, times),
            _ => unreachable!(),
        }
    }
    // Compute all lanes of a column together. The output is written in leaf order.
    // The four timings measure allocation, seed, butterfly, mix + serialization.
    fn mixed<T: Scalar + Send + Sync, const R: usize>(
        &self,
        x: &[T],
        times: &mut [f64; 4],
        a: &Mix,
    ) -> Vec<u8> {
        use std::time::Instant;
        assert_eq!(x.len(), self.d * R);
        let n = self.n();
        let now = Instant::now();
        let mut cols = vec![[T::default(); R]; n];
        let mut data = vec![0u8; n * R * T::SIZE];
        times[0] += now.elapsed().as_secs_f64() * 1000.;
        let now = Instant::now();
        if a.base == 1 {
            for (j, block) in cols.chunks_exact_mut(self.b).enumerate() {
                block.fill(std::array::from_fn(|r| x[r * self.d + j]));
            }
        } else if a.base == 32 {
            let mat = self.seed_basis::<32>();
            workers::divide(
                &mut cols,
                32 * self.b,
                (128 / self.b).max(1),
                |start, part| {
                    for (j, block) in part.chunks_exact_mut(32 * self.b).enumerate() {
                        let off = 32 * (start + j);
                        for (col, row) in block.iter_mut().zip(&mat) {
                            for r in 0..R {
                                let p = r * self.d + off;
                                let msg: &[T; 32] = x[p..p + 32].try_into().unwrap();
                                col[r] = T::dot(msg, row);
                            }
                        }
                    }
                },
            );
        } else {
            assert_eq!(a.base, 4);
            let basis: Vec<_> = (0..4 * self.b).map(|j| self.mds_params(j)).collect();
            workers::divide(
                &mut cols,
                4 * self.b,
                (512 / self.b).max(1),
                |start, part| {
                    for (j, block) in part.chunks_exact_mut(4 * self.b).enumerate() {
                        let j = j + start;
                        for (col, &(u, t)) in block.iter_mut().zip(&basis) {
                            for r in 0..R {
                                let p = r * self.d + 4 * j;
                                col[r] = x[p].madd(x[p + 1], t).madd(x[p + 2].madd(x[p + 3], t), u);
                            }
                        }
                    }
                },
            );
        }
        times[1] += now.elapsed().as_secs_f64() * 1000.;
        let now = Instant::now();
        // Early butterflies stay inside an aligned subtable. At the top the
        // halves cross partitions, so retain the original whole-table pass.
        let parts = workers::count().min((n / 2048).max(1)).next_power_of_two();
        let span = n / parts;
        let cut = self.slopes.partition_point(|s| 2 * s.len() <= span);
        let butterflies = |part: &mut [[T; R]], steps: &[Table<F>]| {
            for s in steps {
                for block in part.chunks_exact_mut(2 * s.len()) {
                    let (lo, hi) = block.split_at_mut(s.len());
                    for ((l, h), &z) in lo.iter_mut().zip(hi).zip(s.iter()) {
                        for r in 0..R {
                            l[r] = l[r].madd(h[r], z);
                            h[r] = l[r] + h[r];
                        }
                    }
                }
            }
        };
        if n % span == 0 && span % (a.base * self.b) == 0 {
            workers::divide(&mut cols, span, 1, |_, part| {
                butterflies(part, &self.slopes[..cut])
            });
            butterflies(&mut cols, &self.slopes[cut..]);
        } else {
            butterflies(&mut cols, &self.slopes);
        }
        times[2] += now.elapsed().as_secs_f64() * 1000.;
        let now = Instant::now();
        workers::divide(&mut data, R * T::SIZE, 512, |start, part| {
            for ((out, ids), weights) in part
                .chunks_exact_mut(R * T::SIZE)
                .zip(a.indices[start * a.width..].chunks_exact(a.width))
                .zip(a.coeff[start * a.width..].chunks_exact(a.width))
            {
                let acc = T::mixed_row(&cols, ids, weights);
                for (v, dst) in acc.iter().zip(out.chunks_exact_mut(T::SIZE)) {
                    v.store_at(dst);
                }
            }
        });
        times[3] += now.elapsed().as_secs_f64() * 1000.;
        data
    }
    fn seed_basis<const K: usize>(&self) -> Vec<[F; K]> {
        let mut mat = vec![[F::ONE; K]; K * self.b];
        for (j, row) in mat.iter_mut().enumerate() {
            let mut stride = K;
            self.seed_factors(j, |u| {
                for idx in (0..K).step_by(stride) {
                    row[idx + stride / 2] = row[idx] * u;
                }
                stride /= 2;
            });
        }
        mat
    }
    // A tile of at most eight message rows shares the seed matrix and slope arrays.
    fn tile<T: Scalar + Send + Sync + std::ops::Sub<Output = T>, const K: usize>(
        &self,
        x: &[T],
        times: &mut [f64; 4],
    ) -> Vec<u8> {
        use std::time::Instant;
        let clock = Instant::now();
        let (n, rows) = (self.n(), self.rows());
        assert_eq!(x.len(), self.d * rows);
        let tile = rows.min(8);
        let mat = self.seed_basis::<K>();
        let mut buf = vec![T::default(); n * tile];
        let mut bytes = vec![0u8; n * rows * T::SIZE];
        times[0] += clock.elapsed().as_secs_f64() * 1000.;
        for (part, input) in x.chunks_exact(tile * self.d).enumerate() {
            let t = Instant::now();
            workers::divide(&mut buf, n, 1, |start, dst| {
                for (m, r) in input[start * self.d..]
                    .chunks_exact(self.d)
                    .zip(dst.chunks_exact_mut(n))
                {
                    for (block, dst) in m.chunks_exact(K).zip(r.chunks_exact_mut(K * self.b)) {
                        let vv: &[T; K] = block.try_into().ok().unwrap();
                        for (val, w) in dst.iter_mut().zip(&mat) {
                            *val = T::dot(vv, w);
                        }
                    }
                }
            });
            times[1] += t.elapsed().as_secs_f64() * 1000.;
            let t = Instant::now();
            workers::divide(&mut buf, n, 1, |_, buf| {
                if K == 8 {
                    for pair in buf.chunks_exact_mut(16 * self.b) {
                        let (lo, hi) = pair.split_at_mut(8 * self.b);
                        for (j, (u, v)) in lo.iter_mut().zip(hi).enumerate() {
                            let z = *v * F((j + 1) as u64);
                            *v = *u - z;
                            *u = *u + z;
                        }
                    }
                }
                for s in &self.slopes {
                    if self.kind.paired() {
                        for pair in buf.chunks_exact_mut(2 * s.len()) {
                            let (lo, hi) = pair.split_at_mut(s.len());
                            for ((u, v), &a) in lo.iter_mut().zip(hi).zip(s.iter()) {
                                *u = u.madd(*v, a);
                                *v = *u + *v;
                            }
                        }
                    } else {
                        let (left, right) = s.split_at(s.len() / 2);
                        for pair in buf.chunks_exact_mut(s.len()) {
                            let (lo, hi) = pair.split_at_mut(left.len());
                            for ((u, v), (&a, &b)) in
                                lo.iter_mut().zip(hi).zip(left.iter().zip(right))
                            {
                                let x = *u;
                                let y = *v;
                                *u = x.madd(y, a);
                                *v = x.madd(y, b);
                            }
                        }
                    }
                }
            });
            times[2] += t.elapsed().as_secs_f64() * 1000.;
            let t = Instant::now();
            let off = part * tile * T::SIZE;
            workers::divide(&mut bytes, rows * T::SIZE, 4096, |start, dst| {
                for (j, col) in dst.chunks_exact_mut(rows * T::SIZE).enumerate() {
                    for (r, slot) in col[off..off + tile * T::SIZE]
                        .chunks_exact_mut(T::SIZE)
                        .enumerate()
                    {
                        buf[r * n + j + start].store_at(slot);
                    }
                }
            });
            times[3] += t.elapsed().as_secs_f64() * 1000.;
        }
        bytes
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn mixed_head_matches_expanded_rows_and_adjoint() {
        let mut gen = Tape::new(b"mixed-head-cross-check-v1");
        for (width, b) in [(14, 8), (32, 8), (74, 4)] {
            let d = 128;
            let n = b * d;
            let mut mix = Mix::head(&mut gen, n, width);
            // Repeated draws, cancellation, zero coefficient and repeated queries.
            mix.indices.to_mut()[1] = mix.indices[0];
            mix.coeff.to_mut()[1] = F(0) - mix.coeff[0];
            mix.coeff.to_mut()[2] = F(0);
            let code = Code {
                access: None,
                eaa: None,
                c: 5,
                b,
                d,
                count: 4,
                kind: Kind::R32p,
                seeds: (0..32 * b * 5).map(|_| gen.base()).collect(),
                slopes: [32 * b, 64 * b]
                    .into_iter()
                    .map(|len| (0..len).map(|_| gen.base()).collect())
                    .collect(),
                mix: Some(mix),
            };
            assert_eq!(code.pp_bytes(), 8 * (32 * b * 5 + 96 * b) + 12 * width * n);
            let x: Vec<F> = (0..d * code.rows()).map(|_| gen.base()).collect();
            let bytes = code.encode(&x);
            let idx = [0, 0, 27, n - 1];
            let eta = gen.vector(idx.len());
            let mut expected = vec![E::ONE; d];
            for (&j, &z) in idx.iter().zip(&eta) {
                let mut row = vec![F(0); d];
                code.terms(j, |mother, c| {
                    let factors = code.factors(mother);
                    assert_eq!(factors.len(), 7);
                    for (a, b) in row.iter_mut().zip(product(c, &factors)) {
                        *a = *a + b;
                    }
                });
                let size = code.rows() * F::SIZE;
                let mut col = &bytes[j * size..(j + 1) * size];
                for msg in x.chunks_exact(d) {
                    let value = row.iter().zip(msg).fold(F(0), |s, (&a, &b)| s + a * b);
                    assert_eq!(F::take(&mut col), Some(value));
                }
                assert!(col.is_empty());
                for (a, &b) in expected.iter_mut().zip(&row) {
                    *a += z * b;
                }
            }
            let mut got = vec![E::ONE; d];
            assert!(code.mixed_adjoint(&idx, &eta, &mut got));
            assert_eq!(got, expected);
            let done = gen.vector(7);
            let terms = idx
                .iter()
                .copied()
                .zip(eta.iter().copied())
                .collect::<Vec<_>>();
            let mut t = expected.into_iter().map(|e| e - E::ONE).collect::<Vec<_>>();
            for &alpha in &done {
                let n = t.len() / 2;
                for i in 0..n {
                    t[i] = t[i] + alpha * (t[i + n] - t[i]);
                }
                t.truncate(n);
            }
            assert_eq!(code.terminal_columns(&done, &terms), Some(t[0]));
        }
    }
    #[test]
    fn aggregate_matches_prior_and_direct_columns() {
        let mut gen = Tape::new(b"terminal-top-factorization");
        // A small complete paired tree suffices. Test both sides of the dot32
        // boundary and the wider fallback. Force both children of many gates.
        for width in [25, 26, 30, 32, 33, 36, 37] {
            let (b, d) = (2, 64);
            let n = b * d;
            let mut slopes = vec![];
            let mut len = b * 4;
            while len < n {
                slopes.push((0..len).map(|_| gen.base()).collect());
                len *= 2;
            }
            let code = Code {
                access: None,
                eaa: None,
                c: 3,
                b,
                d,
                count: 4,
                kind: Kind::R32p,
                seeds: vec![],
                slopes,
                mix: Some(Mix {
                    width,
                    base: 4,
                    indices: (0..n * width).map(|i| ((i * 65) % n) as u32).collect(),
                    coeff: (0..n * width).map(|_| gen.base()).collect(),
                }),
            };
            let terms = [
                (0, gen.ext()),
                (n - 1, gen.ext()),
                (0, gen.ext()),
                (2, E::ZERO),
            ];
            let size = d.ilog2() as usize;
            for done in [vec![E::ZERO; size], vec![E::ONE; size], gen.vector(size)] {
                let mut expected = E::ZERO;
                for (j, z) in terms {
                    code.terms(j, |idx, coeff| {
                        let mut value = E::ONE;
                        let mut pos = 0;
                        code.visit(idx, |f| {
                            value = value * (E::ONE + done[pos] * (f - F::ONE));
                            pos += 1;
                        });
                        expected += z * value * coeff;
                    });
                }
                assert_eq!(code.terminal_columns_prior(&done, &terms), Some(expected));
                assert_eq!(code.split::<1>(&done, &terms), Some(expected));
                assert_eq!(code.split::<2>(&done, &terms), Some(expected));
                assert_eq!(code.split::<3>(&done, &terms), Some(expected));
                assert_eq!(code.split_four(&done, &terms), Some(expected));
                assert_eq!(
                    code.terminal_columns_inner::<true>(&done, &terms),
                    Some(expected)
                );
            }
        }
    }
    #[test]
    fn hybrid_tail_rows_match_expanded_tensors() {
        for (b, d, c) in [(32, 512, 2), (128, 64, 3), (128, 128, 4)] {
            let (width, base) = tail_spec(b, d).unwrap();
            let mut gen = Tape::new(b"tail-rows-match");
            let n = b * d;
            let mut slopes = vec![];
            let mut len = b * base;
            while len < n {
                slopes.push((0..len).map(|_| gen.base()).collect());
                len *= 2;
            }
            let indices = (0..n * width).map(|_| gen.index(n) as u32).collect();
            let coeff = (0..n * width).map(|_| gen.base()).collect();
            let code = Code {
                access: None,
                eaa: None,
                c,
                b,
                d,
                count: 2,
                kind: Kind::R32p,
                seeds: vec![],
                slopes,
                mix: Some(Mix {
                    width,
                    base,
                    indices,
                    coeff,
                }),
            };
            for i in 0..4 * b {
                let (u, t) = code.mds_params(i);
                assert_eq!(u * F(521), t * t + F(521 * (i / (2 * b)) as u64));
            }
            let x = gen.vector(d * code.rows());
            let data = code.encode(&x);
            for j in [0, 1, n / 3, n / 2, n - 1] {
                let mut row = vec![F(0); d];
                code.terms(j, |mother, w| {
                    let u = product(w, &code.factors(mother));
                    assert_eq!(u.len(), d);
                    for (dst, r) in row.iter_mut().zip(u) {
                        *dst = *dst + r;
                    }
                });
                let offset = j * code.rows() * E::SIZE;
                let mut col = &data[offset..offset + code.rows() * E::SIZE];
                for msg in x.chunks_exact(d) {
                    let val = row.iter().zip(msg).fold(E::ZERO, |z, (&w, &u)| z + u * w);
                    assert_eq!(E::take(&mut col), Some(val));
                }
                assert!(col.is_empty());
            }
        }
    }
    #[test]
    fn rows_match_encoder() {
        for kind in [
            Kind::R32,
            Kind::R16,
            Kind::V16,
            Kind::Pair8,
            Kind::Pair8p,
            Kind::R16p,
            Kind::R32p,
        ] {
            let pp = Public::with_kind(10, &[(2, 3, 3), (3, 5, 2)], 3, 1, 9, kind, false);
            for code in &pp.stages {
                let x: Vec<F> = (0..code.d * code.rows())
                    .map(|i| F((3 + i * i) as u64))
                    .collect();
                let bytes = code.encode(&x);
                let mut s = bytes.as_slice();
                for j in 0..code.n() {
                    let row = product(F::ONE, &code.factors(j));
                    for r in x.chunks_exact(code.d) {
                        let val = row.iter().zip(r).fold(F(0), |acc, (&a, &b)| acc + a * b);
                        assert_eq!(Some(val), F::take(&mut s));
                    }
                }
                assert!(s.is_empty());
            }
        }
    }
}
