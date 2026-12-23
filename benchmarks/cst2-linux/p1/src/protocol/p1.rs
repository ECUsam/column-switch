//! P1: one anchor, cubic bridge, sixfold linear head and short RS.
use super::*;
use crate::{
    p1code::Linear,
    rpoly,
    wire31::{self, Reader},
};
const N0: usize = 98304;
const N1: usize = 16384;
const S1: usize = 34;
const TERMS: usize = rpoly::ZLEN;
const G1: usize = 1024 + TERMS - 1;
const GATE0: u64 = 1 << 53;
const GATE1: u64 = 1 << 52;
pub const P1_CM: usize = 56;
const ZLEN: usize = 96 * TERMS;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Eaa,
    Taylor,
}
impl Kind {
    pub fn queries(self) -> usize {
        match self {
            Self::Eaa => 106,
            Self::Taylor => 138,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Eaa => "eaa",
            Self::Taylor => "taylor",
        }
    }
    pub fn cap(self) -> usize {
        match self {
            Self::Eaa => 94209,
            Self::Taylor => 111041,
        }
    }
}
pub struct Parameters {
    id: Hash,
    kind: Kind,
    code: Linear,
}
pub struct Bound<'a> {
    id: Hash,
    raw: &'a [u32],
    tree: Tree,
    cm: [u8; P1_CM],
    anchor_rows: Vec<E>,
    anchor_w: Vec<E>,
}
impl Bound<'_> {
    pub fn bytes(&self) -> &[u8; P1_CM] {
        &self.cm
    }
}
// Uniform distinct indices, in draw order, including for the non-binary-length head.
fn distinct(t: &mut Tape, n: usize, s: usize) -> Vec<usize> {
    assert!(s <= n);
    let domain = n.next_power_of_two();
    let mut a = Vec::with_capacity(s);
    while a.len() < s {
        let j = t.index(domain);
        if j < n && !a.contains(&j) {
            a.push(j)
        }
    }
    a
}
#[inline(always)]
fn limbs(E(F(a, b), F(c, d), F(e, f)): E) -> [u32; 6] {
    [a, b, c, d, e, f]
}
#[inline(always)]
fn slot(a: [u128; 6]) -> E {
    let [u, v, w, x, y, z] = a.map(|x| (x % P as u128) as u32);
    E(F(u, v), F(w, x), F(y, z))
}
#[inline]
fn dot_base(row: &[u32], v: &[E]) -> E {
    debug_assert_eq!(row.len(), v.len());
    // Four products of canonical 31-bit words fit into a u64.
    let mut out = [0u128; 6];
    for (aa, bb) in row.chunks(4).zip(v.chunks(4)) {
        let mut s = [0u64; 6];
        for (&x, &y) in aa.iter().zip(bb) {
            let b = limbs(y);
            for i in 0..6 {
                s[i] += x as u64 * b[i] as u64;
            }
        }
        for i in 0..6 {
            out[i] += s[i] as u128;
        }
    }
    slot(out)
}
fn by_row(input: &[u32], f: &[E]) -> Vec<E> {
    input.par_chunks_exact(K).map(|a| dot_base(a, f)).collect()
}
fn project(input: &[u32], pi: &[E]) -> Vec<E> {
    assert_eq!(pi.len(), 64);
    let mut x = vec![E::ZERO; K];
    let c: [_; 64] = std::array::from_fn(|i| limbs(pi[i]));
    x.par_chunks_mut(256).enumerate().for_each(|(b, dst)| {
        let mut total = [[0u128; 6]; 256];
        for j in (0..64).step_by(4) {
            let i = j * K + b * 256;
            for (o, a) in total.iter_mut().enumerate() {
                let [x0, x1, x2, x3] = [
                    input[i + o],
                    input[i + o + K],
                    input[i + o + 2 * K],
                    input[i + o + 3 * K],
                ]
                .map(u64::from);
                for k in 0..6 {
                    a[k] += (x0 * c[j][k] as u64
                        + x1 * c[j + 1][k] as u64
                        + x2 * c[j + 2][k] as u64
                        + x3 * c[j + 3][k] as u64) as u128;
                }
            }
        }
        for (v, t) in dst.iter_mut().zip(total) {
            *v = slot(t);
        }
    });
    x
}
fn project_leaf(leaf: &[u8], pi: &[E]) -> Option<E> {
    if leaf.len() != 256 {
        return None;
    }
    let x: [u32; 64] =
        std::array::from_fn(|i| u32::from_le_bytes(leaf[4 * i..4 * i + 4].try_into().unwrap()));
    if x.iter().any(|&y| y >= P) {
        return None;
    }
    Some(dot_base(&x, pi))
}
fn curve(g0: &[E], g1: &[E], u: &[E], t: E) -> Vec<E> {
    let k = t * (t - E::ONE);
    (0..64)
        .map(|i| g0[i] + t * (g1[i] - g0[i]) + k * u[i])
        .collect()
}
fn multipliers(t: &mut Tape) -> Vec<u32> {
    (0..ZLEN).map(|_| t.limb()).collect()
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
    pub fn new(seed: Hash, kind: Kind) -> Self {
        assert!(!merkle::b3() && !cfg!(feature = "raw32"));
        let id = Sha3_256::new()
            .chain_update(b"CST2/P1/v1/params")
            .chain_update(P.to_le_bytes())
            .chain_update([kind as u8])
            .chain_update(seed)
            .finalize()
            .into();
        Self {
            id,
            kind,
            code: Linear::new(seed, kind == Kind::Taylor),
        }
    }
    pub fn max_bytes(&self) -> usize {
        self.kind.cap()
    }
    pub fn pp_bytes(&self) -> usize {
        self.code.bytes()
    }
    fn anchor(&self, root: &Hash) -> Vec<E> {
        let mut t = Tape::new(b"CST2/P1/v1/anchor");
        t.absorb(0, &self.id);
        t.absorb(1, root);
        t.vector(20)
    }
    fn transcript(&self, cm: &[u8], r: &[E], value: E) -> Tape {
        let mut t = Tape::new(b"CST2/P1/v1/open");
        t.absorb(0, &self.id);
        t.absorb(1, cm);
        t.absorb(2, &bytes(r));
        t.absorb(3, &bytes(&[value]));
        t
    }
    pub fn commit<'a>(&self, input: &'a [u32], tm: &mut Timings) -> Option<Bound<'a>> {
        if input.len() != N || input.iter().any(|&x| x >= P) {
            return None;
        }
        let now = Instant::now();
        let encoded = self.code.encode(input);
        tm.encode_ns += elapsed(now);
        let now = Instant::now();
        let tree = Tree::head(encoded);
        tm.tree_ns += elapsed(now);
        let root = tree.root();
        let h = self.anchor(&root);
        let anchor_w = eq(&h[6..]);
        let anchor_rows = by_row(input, &anchor_w);
        let v1 = dot(&eq(&h[..6]), &anchor_rows);
        let mut cm = [0; P1_CM];
        cm[..32].copy_from_slice(&root);
        cm[32..].copy_from_slice(&bytes(&[v1]));
        Some(Bound {
            id: self.id,
            raw: input,
            tree,
            cm,
            anchor_rows,
            anchor_w,
        })
    }
    pub fn open(&self, c: &Bound<'_>, r: &[E], value: E, tm: &mut Timings) -> Option<Vec<u8>> {
        if c.id != self.id || r.len() != 20 || !canonical(value) || !r.iter().all(|&x| canonical(x))
        {
            return None;
        }
        let mut t = self.transcript(c.bytes(), r, value);
        let mut out = Vec::with_capacity(self.max_bytes() - P1_CM);
        let now = Instant::now();
        let u = t.vector(64);
        let g0 = eq(&r[..6]);
        let anchor = self.anchor(&c.tree.root());
        let g1 = eq(&anchor[..6]);
        let f = eq(&r[6..]);
        let a = by_row(c.raw, &f);
        if dot(&a, &g0) != value {
            return None;
        }
        // The two coefficients of (p(t)-linear_interpolant(t))/(t(t-1)).
        let delta: Vec<_> = (0..64).map(|i| c.anchor_rows[i] - a[i]).collect();
        let dg: Vec<_> = (0..64).map(|i| g1[i] - g0[i]).collect();
        let coeff = [dot(&dg, &delta) + dot(&u, &a), dot(&u, &delta)];
        send_frame(&mut t, &mut out, 21, &coeff);
        let tau = t.ext();
        let pi = curve(&g0, &g1, &u, tau);
        let mut x = project(c.raw, &pi);
        let mut w = f;
        w.par_iter_mut()
            .enumerate()
            .for_each(|(i, v)| *v += tau * (c.anchor_w[i] - *v));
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
        let ids = distinct(&mut t, N0, self.kind.queries());
        let eta = t.vector(self.kind.queries());
        let start = out.len();
        wire31::path(&mut out, &ids, 256, c.tree.open(&ids));
        t.absorb(28, &out[start..]);
        let now = Instant::now();
        self.code.add(&mut w, &ids, &eta);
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
        let ids2 = distinct(&mut t, N1, S1);
        let start = out.len();
        wire31::path(&mut out, &ids2, 384, tail.open(&ids2));
        t.absorb(29, &out[start..]);
        for _ in 0..5 {
            reduce(&mut t, &mut out, &mut x, &mut w);
        }

        (out.len() + P1_CM <= self.max_bytes()).then_some(out)
    }
    pub fn verify(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        self.check(cm, r, value, proof).is_some()
    }
    fn check(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> Option<()> {
        if r.len() != 20
            || !r.iter().all(|&x| canonical(x))
            || !canonical(value)
            || cm.len() != P1_CM
            || proof.len() > self.max_bytes() - P1_CM
        {
            return None;
        }
        let mut src = Reader::<false>::new(proof);
        let root = cm[..32].try_into().ok()?;
        let v1 = E::take(&mut &cm[32..])?;
        let a = self.anchor(&root);
        let mut t = self.transcript(cm, r, value);
        let u = t.vector(64);
        let c = recv_frame(&mut t, &mut src, 21, 2)?;
        let tau = t.ext();
        let pi = curve(&eq(&r[..6]), &eq(&a[..6]), &u, tau);
        let mut nu = value + tau * (v1 - value) + tau * (tau - E::ONE) * (c[0] + tau * c[1]);
        let mut challenges = Vec::with_capacity(14);
        let tail = Hash::try_from(src.plain(32)?).ok()?;
        t.absorb(5, &tail);
        let z = multipliers(&mut t);
        let g1 = recv_poly(&mut t, &mut src, 26, G1)?;
        pow::read(&mut t, GATE0, &mut src.plain(8)?)?;
        let ids = distinct(&mut t, N0, self.kind.queries());
        let eta = t.vector(self.kind.queries());
        let cursor = src.src;
        let raw = src.leaves(&ids, 256)?;
        let leaves = src.authenticate(root, N0, 256, &ids, &raw)?;
        for (leaf, &e) in leaves.iter().zip(&eta) {
            nu += e * project_leaf(leaf, &pi)?;
        }
        t.absorb(28, &cursor[..cursor.len() - src.src.len()]);
        for _ in 0..9 {
            nu = step(&mut t, &mut src, &mut challenges, nu)?;
        }
        let h = recv_frame(&mut t, &mut src, 8, 32)?;
        let (zeta, l) = power_basis(&mut t, &challenges);
        let g2 = recv_poly(&mut t, &mut src, 27, 1184)?;
        if !rpoly::linkage(&h, &g2, &challenges, zeta) {
            return None;
        }
        pow::read(&mut t, GATE1, &mut src.plain(8)?)?;
        let last = distinct(&mut t, N1, S1);
        let cursor = src.src;
        let raw = src.leaves(&last, 384)?;
        let leaves = src.authenticate(tail, N1, 384, &last, &raw)?;
        if !crate::fastcheck::columns(&last, &leaves, &z, &g1, &l, &g2, N1) {
            return None;
        }
        t.absorb(29, &cursor[..cursor.len() - src.src.len()]);
        for _ in 0..5 {
            nu = step(&mut t, &mut src, &mut challenges, nu)?;
        }
        if !src.src.is_empty() {
            return None;
        }
        let w = (E::ONE - tau) * fold::eq_eval(&r[6..], &challenges)
            + tau * fold::eq_eval(&a[6..], &challenges)
            + self.code.eval(&ids, &eta, &challenges);
        (nu == dot(&h, &eq(&challenges[9..])) * w).then_some(())
    }
}
