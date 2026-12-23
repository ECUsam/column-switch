//! Two roots. The first polynomial precedes every query to the head.
//! Both tail identities are checked on the same authenticated columns.
use super::*;
use crate::{
    rpoly,
    wire31::{self, Reader},
};

const SIX: bool = cfg!(feature = "six");
const N0: usize = if SIX { 98304 } else { 131072 };
const S0: usize = if SIX { 84 } else { 72 };
const LARGE: bool = cfg!(feature = "large-tail");
const N1: usize = if LARGE { 32768 } else { 16384 };
const S1: usize = if LARGE { 30 } else { 37 };
const TERMS: usize = if LARGE { 360 } else { 272 };
const G1: usize = 1024 + TERMS - 1;
const GATE0: u64 = 8083118338527113;
const GATE1: u64 = 4047105660233115;
const ZLEN: usize = 96 * TERMS;
const FIXED: usize = CM_BYTES
    + 32
    + 16
    + wire31::size(768)
    + wire31::size(G1)
    + wire31::size(1184)
    + wire31::size(192)
    + 14 * wire31::size(12);
const HEAD_CAP: usize = (if SIX { 48_768 } else { 43_264 }) - (256 - wire31::size(64)) * S0;
const TAIL_CAP: usize = (if LARGE { 21_184 } else { 24_544 }) - (384 - wire31::size(96)) * S1;
pub const MAX_TOTAL: usize = FIXED + HEAD_CAP + TAIL_CAP;

/// Resolved compile-time configuration. Changing the verifier implementation
/// has no effect on domain separation, row counts or the proof format.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub struct Configuration {
    pub name: &'static str,
    pub head: usize,
    pub tail: usize,
    pub queries: [usize; 2],
    pub terms: usize,
    pub bits: u8,
    pub max_total_bytes: usize,
}
pub const CONFIGURATION: Configuration = Configuration {
    name: match (SIX, LARGE) {
        (false, false) => "standard",
        (true, false) => "lite",
        (false, true) => "compact",
        (true, true) => "combined",
    },
    head: N0,
    tail: N1,
    queries: [S0, S1],
    terms: TERMS,
    bits: if cfg!(feature = "raw32") { 32 } else { 31 },
    max_total_bytes: MAX_TOTAL,
};
fn head_queries(t: &mut Tape) -> Vec<usize> {
    (0..S0)
        .map(|_| loop {
            let j = t.index(131072);
            if j < N0 {
                break j;
            }
        })
        .collect()
}

pub struct Parameters {
    common: Public,
}

fn send_poly(t: &mut Tape, buf: &mut Vec<u8>, tag: u8, poly: &[u32]) {
    let start = buf.len();
    for a in poly {
        buf.extend_from_slice(&a.to_le_bytes());
    }
    t.absorb(tag, &buf[start..]);
    wire31::finish(buf, start);
}
fn send_frame(t: &mut Tape, out: &mut Vec<u8>, tag: u8, x: &[E]) {
    let start = out.len();
    send(t, out, tag, x);
    wire31::finish(out, start);
}
fn recv_frame<const EXPORT: bool>(
    t: &mut Tape,
    src: &mut Reader<'_, EXPORT>,
    tag: u8,
    n: usize,
) -> Option<Vec<E>> {
    if wire31::DIRECT {
        let mut out = vec![E::ZERO; n];
        src.extensions(t, tag, &mut out)?;
        return Some(out);
    }
    let data = src.fields(n * 6)?;
    recv(t, &mut &data[..], tag, n)
}
fn recv_poly<const EXPORT: bool>(
    t: &mut Tape,
    src: &mut Reader<'_, EXPORT>,
    tag: u8,
    n: usize,
) -> Option<Vec<u32>> {
    if wire31::DIRECT {
        let mut out = vec![0; n];
        src.coefficients(t, tag, &mut out)?;
        return Some(out);
    }
    let data = src.fields(n)?;
    let mut v = Vec::with_capacity(n);
    for chunk in data.chunks_exact(4) {
        let a = u32::from_le_bytes(chunk.try_into().ok()?);
        if a >= P {
            return None;
        }
        v.push(a);
    }
    t.absorb(tag, &data);
    Some(v)
}
fn multipliers(t: &mut Tape) -> Vec<u32> {
    // Independent (xi_j, alpha_j), in coefficient order. Row 0 is xi.
    // The threshold k+3r is required for the monomial powers lemma.
    let mut z = vec![0u32; ZLEN];
    let mut alpha = [0u32; TERMS];
    for (j, a) in alpha.iter_mut().enumerate() {
        z[j] = t.limb();
        *a = t.limb();
    }
    rpoly::expand(&mut z, &alpha);
    z
}
fn power_basis(t: &mut Tape, point: &[E]) -> (E, Vec<u32>) {
    loop {
        let z = t.ext();
        if let Some(weights) = rpoly::weights(point, z) {
            return (z, weights);
        }
    }
}
fn reduce(t: &mut Tape, out: &mut Vec<u8>, x: &mut Vec<E>, w: &mut Vec<E>) -> E {
    let g = fold::reply(x, w, &[]);
    send_frame(t, out, 11, &g[..2]);
    let a = t.ext();
    fold::fold(x, w, &[], a);
    a
}
fn step<const EXPORT: bool>(
    t: &mut Tape,
    src: &mut Reader<'_, EXPORT>,
    point: &mut Vec<E>,
    nu: E,
) -> Option<E> {
    // Fourteen 12-limb frames per proof. Avoid both heap buffers.
    let mut pair = [E::ZERO; 2];
    let fallback;
    let g: &[E] = if wire31::DIRECT {
        src.extensions(t, 11, &mut pair)?;
        &pair
    } else {
        fallback = recv_frame(t, src, 11, 2)?;
        &fallback
    };
    let a = t.ext();
    point.push(a);
    Some(update(nu, g, E::ZERO, a))
}
impl Parameters {
    pub fn new(seed: Hash) -> Self {
        Self::build(seed, false)
    }
    pub fn verifier(seed: Hash) -> Self {
        Self::build(seed, true)
    }
    fn build(seed: Hash, lean: bool) -> Self {
        assert!(!merkle::b3(), "the rational profile requires SHA-256");
        let mut d = Sha3_256::new();
        if LARGE && SIX {
            d.update(b"CST2/rational/v3/rs-98304-32768/powers-359/2101/84-30/cosets");
        } else if LARGE {
            d.update(b"CST2/rational/v3/rs-131072-32768/powers-359/2101/72-30/9+5");
        } else if SIX {
            d.update(b"CST2/rational/v2/rs-98304-16384/powers-271/1837/84-37/cosets");
        } else {
            d.update(b"CST2/rational/v2/rs-131072-16384/96x1024/powers-271/1837/72-37/9+5");
        }
        d.update(P.to_le_bytes());
        d.update(seed);
        Self {
            common: Public {
                head: Head::Rs(if lean { Rs::verifier(N0) } else { Rs::new(N0) }),
                tails: vec![],
                id: d.finalize().into(),
                lengths: [N0, N1, 0],
                draws: [S0, S1, 0],
                gates: [GATE0, GATE1, 0],
            },
        }
    }
    pub fn max_bytes(&self) -> usize {
        MAX_TOTAL
    }
    pub fn pp_bytes(&self) -> usize {
        self.common.pp_bytes()
    }
    pub fn commit(&self, input: &[u32], tm: &mut Timings) -> Option<Commitment> {
        if self.pp_bytes() == 0 {
            return None;
        }
        self.common.commit(input, tm)
    }
    /// Opening releases the packed table once the projection has consumed
    /// it, so a commitment opens once; its bytes stay available.
    pub fn open(&self, c: &mut Commitment, r: &[E], value: E, tm: &mut Timings) -> Option<Vec<u8>> {
        if self.pp_bytes() == 0
            || c.id != self.common.id
            || r.len() != 20
            || !r.iter().all(|&x| canonical(x))
            || !canonical(value)
        {
            return None;
        }
        if c.packed.len() != 32 * K {
            return None;
        }
        let mut t = self.common.transcript(&c.cm, r, value);
        let mut out = Vec::with_capacity(self.max_bytes() - CM_BYTES);
        let now = Instant::now();
        let h = self.common.anchor(&c.tree.root());
        let (mut w, (anchor, anchor2)) = rayon::join(
            || eq(&r[6..]),
            || rayon::join(|| eq(&h[5..19]), || eq(&h[24..38])),
        );
        let (a, b): (Vec<_>, Vec<_>) = c
            .packed
            .par_chunks_exact(K)
            .map(|row| crate::project::dotp_pair(row, &w))
            .unzip();
        if raw_value(&a, &b, r) != value {
            return None;
        }
        let packed = std::mem::take(&mut c.packed);
        // One transcript frame, directly serialized into the proof buffer.
        for rows in [&a, &b, &c.anchor_rows, &c.anchor_rows2] {
            for x in rows {
                x.put(&mut out);
            }
        }
        t.absorb(21, &out);
        wire31::finish(&mut out, 0);
        let p = t.vector(32);
        let beta = t.vector(4);
        let mut x = vec![E::ZERO; K];
        rayon::join(
            || crate::project::combine(&p, &packed, &mut x),
            || {
                w.par_chunks_mut(512).enumerate().for_each(|(j, ww)| {
                    let offset = 512 * j;
                    for (l, u) in ww.iter_mut().enumerate() {
                        // Compute the conjugate in the same pass as the
                        // weighted sum. Avoid a separate 384 KiB vector.
                        *u = beta[0] * *u
                            + beta[1] * u.inv_frob()
                            + beta[2] * anchor[offset + l]
                            + beta[3] * anchor2[offset + l]
                    }
                })
            },
        );
        // The projection was the last use of these. Returning their pages to
        // the system costs about half a millisecond, so a pool worker does it
        // while the first tail is encoded; the peak falls at once.
        rayon::spawn(move || drop((packed, anchor, anchor2)));
        tm.project_ns += elapsed(now);

        let now = Instant::now();
        let f = rpoly::coefficients(&x);
        let data = rpoly::encode(&f);
        tm.encode_ns += elapsed(now);
        let now = Instant::now();
        let tail = Tree::new(data, 384);
        tm.tree_ns += elapsed(now);
        let root = tail.root();
        out.extend(root);
        t.absorb(5, &root);
        let now = Instant::now();
        let z = multipliers(&mut t);
        let g1 = rpoly::first(&f, &z);
        assert_eq!(g1.len(), G1);
        send_poly(&mut t, &mut out, 26, &g1);
        tm.direction_ns += elapsed(now);
        pow::write(&mut t, GATE0, &mut out, &mut tm.gates);
        let ids = head_queries(&mut t);
        let eta = t.vector(S0);
        wire31::path(&mut out, &ids, 256, c.tree.open(&ids));
        let now = Instant::now();
        self.common.add(0, &mut w, &ids, &eta);
        tm.transpose_ns += elapsed(now);
        let point: Vec<_> = (0..9)
            .map(|_| reduce(&mut t, &mut out, &mut x, &mut w))
            .collect();
        assert_eq!(x.len(), 32);
        send_frame(&mut t, &mut out, 8, &x);
        let now = Instant::now();
        let (_zeta, l) = power_basis(&mut t, &point);
        let g2 = rpoly::second(&f, &l);
        assert_eq!(g2.len(), 1184);
        send_poly(&mut t, &mut out, 27, &g2);
        tm.direction_ns += elapsed(now);
        pow::write(&mut t, GATE1, &mut out, &mut tm.gates);
        let ids2 = queries(&mut t, N1, S1);
        wire31::path(&mut out, &ids2, 384, tail.open(&ids2));
        for _ in 0..5 {
            reduce(&mut t, &mut out, &mut x, &mut w);
        }
        (out.len() + CM_BYTES <= MAX_TOTAL).then_some(out)
    }
    pub fn verify(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        self.check::<false, false>(cm, r, value, proof).is_some()
    }
    pub fn verify_parallel(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        self.check::<true, false>(cm, r, value, proof).is_some()
    }
    /// Verify and reconstruct the uncompressed opening for interoperability tests.
    pub fn canonical_opening(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> Option<Vec<u8>> {
        self.check::<false, true>(cm, r, value, proof)
    }
    fn check<const PAR: bool, const EXPORT: bool>(
        &self,
        cm: &[u8],
        r: &[E],
        value: E,
        src: &[u8],
    ) -> Option<Vec<u8>> {
        #[cfg(feature = "profile-verify")]
        let (mut tick, mut timings) = (Instant::now(), [0u128; 16]);
        macro_rules! mark {
            ($i:expr) => {
                #[cfg(feature = "profile-verify")]
                {
                    let next = Instant::now();
                    timings[$i] += next.duration_since(tick).as_nanos();
                    tick = next;
                }
            };
        }
        if r.len() != 20
            || !r.iter().all(|&x| canonical(x))
            || !canonical(value)
            || cm.len() != CM_BYTES
            || src.len() > self.max_bytes() - CM_BYTES
        {
            return None;
        }
        let mut src = Reader::<EXPORT>::new(src);
        let root = cm[..32].try_into().ok()?;
        let v = E::take(&mut &cm[32..56])?;
        let v2 = E::take(&mut &cm[56..80])?;
        let anchor = self.common.anchor(&root);
        let mut t = self.common.transcript(cm, r, value);
        let a = recv_frame(&mut t, &mut src, 21, 128)?;
        if raw_value(&a[..32], &a[32..64], r) != value
            || dot(&a[64..96], &eq(&anchor[..5])) != v
            || dot(&a[96..128], &eq(&anchor[19..24])) != v2
        {
            return None;
        }
        let weights = t.vector(32);
        let beta = t.vector(4);
        let mut nu = (0..4).fold(E::ZERO, |s, j| {
            s + beta[j] * dot(&a[j * 32..j * 32 + 32], &weights)
        });
        let mut challenges = Vec::<E>::with_capacity(14);

        mark!(0);
        let tail = Hash::try_from(src.plain(32)?).ok()?;
        t.absorb(5, &tail);
        let z = multipliers(&mut t);
        mark!(1);
        let g1 = recv_poly(&mut t, &mut src, 26, G1)?;
        pow::read(&mut t, GATE0, &mut src.plain(8)?)?;
        let ids = head_queries(&mut t);
        let eta = t.vector(S0);
        mark!(2);
        let y = {
            let raw = src.leaves(&ids, 256)?;
            mark!(3);
            let opened = src.authenticate(root, N0, 256, &ids, &raw)?;
            mark!(4);
            if cfg!(feature = "legacy-aux") {
                project_inputs(opened, 0, &weights)?
            } else {
                crate::short_products::project(&opened, &weights)?
            }
        };
        mark!(5);
        nu += dot(&eta, &y);
        for _ in 0..9 {
            nu = step(&mut t, &mut src, &mut challenges, nu)?;
        }
        let h = recv_frame(&mut t, &mut src, 8, 32)?;
        mark!(6);
        let (zeta, l) = power_basis(&mut t, &challenges);
        mark!(7);
        let g2 = recv_poly(&mut t, &mut src, 27, 1184)?;
        mark!(8);
        if !rpoly::linkage(&h, &g2, &challenges, zeta) {
            return None;
        }
        mark!(9);
        pow::read(&mut t, GATE1, &mut src.plain(8)?)?;
        let last = queries(&mut t, N1, S1);
        mark!(10);
        let raw = src.leaves(&last, 384)?;
        mark!(11);
        let leaves = src.authenticate(tail, N1, 384, &last, &raw)?;
        mark!(12);
        let verify_batch = |ids: &[usize], leaves: &[&[u8]]| {
            crate::fastcheck::columns(ids, leaves, &z, &g1, &l, &g2, N1)
        };
        let valid = if PAR {
            last.par_chunks(8)
                .zip(leaves.par_chunks(8))
                .all(|(i, l)| verify_batch(i, l))
        } else {
            verify_batch(&last, &leaves)
        };
        if !valid {
            return None;
        }
        mark!(13);
        for _ in 0..5 {
            nu = step(&mut t, &mut src, &mut challenges, nu)?;
        }
        if !src.src.is_empty() {
            return None;
        }
        let conj: Vec<_> = r[6..].iter().map(|x| x.inv_frob()).collect();
        let mut w = beta[0] * fold::eq_eval(&r[6..], &challenges)
            + beta[1] * fold::eq_eval(&conj, &challenges)
            + beta[2] * fold::eq_eval(&anchor[5..19], &challenges)
            + beta[3] * fold::eq_eval(&anchor[24..38], &challenges);

        let Head::Rs(rs) = &self.common.head else {
            return None;
        };
        mark!(14);
        w += rs.eval_batch(&ids, &eta, &challenges);
        mark!(15);
        #[cfg(feature = "profile-verify")]
        if !PAR && !EXPORT {
            let _ = tick;
            PROFILE.with(|x| {
                let old = x.get();
                x.set(std::array::from_fn(|j| old[j] + timings[j]));
            });
        }
        (nu == dot(&h, &eq(&challenges[9..])) * w).then_some(src.expanded)
    }
}

#[cfg(feature = "profile-verify")]
pub const STAGES: [&str; 16] = [
    "claims", "powers", "query1", "unpack1", "path1", "project", "sum1", "basis", "query2", "link",
    "draw2", "unpack2", "path2", "columns", "sum2", "rs",
];
#[cfg(feature = "profile-verify")]
thread_local! { static PROFILE: std::cell::Cell<[u128; 16]> = const { std::cell::Cell::new([0; 16]) }; }
#[cfg(feature = "profile-verify")]
pub fn take_profile() -> [u128; 16] {
    PROFILE.with(|x| x.replace([0; 16]))
}
