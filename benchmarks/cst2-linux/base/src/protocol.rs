//! Fixed 20-variable multilinear commitments, public point, MSB first.
pub mod rational;
use crate::{
    code::Code,
    field::{E, F, P},
    fold::{self, eq},
    merkle::{self, Hash, Tree},
    pow,
    rs::Rs,
    Tape,
};
use rayon::prelude::*;
use sha3::{Digest, Sha3_256};
use std::time::Instant;
const K: usize = 1 << 14;
pub const N: usize = 64 * K;
const SEEDS: [usize; 2] = [34, 34];
const GATES: [u64; 3] = [7611029118408539, 3948581153541897, 60930215699414710];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Swift,
    Diagonal,
    D16,
    DLong,
    Lift,
    LiftShort,
    Dense8,
    Dense16,
    DenseLong,
    Wide,
    Short,
    Wide8,
    WideRS,
    ShortRS,
    /// Three tables: the RS head at the DKT first-order threshold with two
    /// anchors, then mixed tails on Reed-Solomon mothers (d = 19, 15).
    Hybrid,
}
impl Profile {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "swift" => Self::Swift,
            "diagonal" => Self::Diagonal,
            "d16" => Self::D16,
            "dlong" => Self::DLong,
            "lift" => Self::Lift,
            "liftshort" => Self::LiftShort,
            "dense8" => Self::Dense8,
            "dense16" => Self::Dense16,
            "denselong" => Self::DenseLong,
            "wide" => Self::Wide,
            "short" => Self::Short,
            "wide8" => Self::Wide8,
            "widers" => Self::WideRS,
            "shortrs" => Self::ShortRS,
            "hybrid" => Self::Hybrid,
            _ => return None,
        })
    }
    pub fn schedule(self) -> ([usize; 3], [u64; 3]) {
        let gates = if self == Self::Hybrid {
            [8083118338527113, 4047105660233115, 13428962011874402]
        } else {
            GATES
        };
        let ns = match self {
            Self::Hybrid => [108, 41, 32],
            Self::Dense8 => [122, 59, 48],
            Self::Dense16 => [115, 57, 47],
            Self::DenseLong => [115, 57, 39],
            Self::Swift | Self::Diagonal => [134, 62, 51],
            Self::D16 => [128, 62, 51],
            Self::DLong => [134, 62, 43],
            Self::Lift | Self::Wide => [136, 63, 43],
            Self::LiftShort | Self::Short => [136, 63, 52],
            Self::Wide8 => [145, 63, 43],
            Self::WideRS => [117, 58, 40],
            Self::ShortRS => [117, 58, 48],
        };
        (ns, gates)
    }
}
enum Head {
    Paired(Code),
    Rs(Rs),
}
pub struct Public {
    head: Head,
    tails: Vec<Code>,
    id: Hash,
    lengths: [usize; 3],
    draws: [usize; 3],
    gates: [u64; 3],
}
/// The root and two 19-variable anchor evaluations (5 row bits, 14 column
/// bits). This experimental format has its own setup and commitment size.
pub const CM_BYTES: usize = 80;
pub struct Commitment {
    packed: Vec<F>,
    tree: Tree,
    anchor_rows: Vec<E>,
    anchor_rows2: Vec<E>,
    cm: [u8; CM_BYTES],
    id: Hash,
}
/// A verifier-only view. Paired codes regenerate indexed taps and RS uses
/// direct roots of unity. Dense and diagonal profiles store the seed material.
pub struct Verifier(Public);
impl Verifier {
    pub fn new(seed: [u8; 32], profile: Profile) -> Self {
        Self(Public::build(seed, profile, true))
    }
    pub fn verify(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        self.0.verify(cm, r, value, proof)
    }
    pub fn pp_bytes(&self) -> usize {
        self.0.pp_bytes()
    }
}
impl Commitment {
    pub fn bytes(&self) -> &[u8; CM_BYTES] {
        &self.cm
    }
}
#[derive(Default)]
pub struct Timings {
    pub encode_ns: u128,
    pub tree_ns: u128,
    pub project_ns: u128,
    pub direction_ns: u128,
    pub transpose_ns: u128,
    pub gates: Vec<pow::Receipt>,
}
fn elapsed(t: Instant) -> u128 {
    t.elapsed().as_nanos()
}
impl Public {
    /// Fix the public setup independently of the prover.
    pub fn new(seed: [u8; 32], profile: Profile) -> Self {
        Self::build(seed, profile, false)
    }
    fn build(seed: [u8; 32], profile: Profile, lean: bool) -> Self {
        let (draws, gates) = profile.schedule();
        let mut d = Sha3_256::new();
        let lengths = [
            65536,
            32768,
            if matches!(
                profile,
                Profile::Dense8
                    | Profile::Dense16
                    | Profile::Swift
                    | Profile::Diagonal
                    | Profile::D16
                    | Profile::LiftShort
                    | Profile::Short
                    | Profile::ShortRS
                    | Profile::Hybrid
            ) {
                8192
            } else {
                16384
            },
        ];
        let rs = matches!(
            profile,
            Profile::WideRS | Profile::ShortRS | Profile::Hybrid
        );
        const MIXED: [usize; 2] = [19, 15];
        if profile == Profile::Hybrid {
            d.update(b"/hybrid3-v1/rs-mother/");
            for m in MIXED {
                d.update((m as u32).to_le_bytes());
            }
        }
        let dense = matches!(
            profile,
            Profile::Dense8 | Profile::Dense16 | Profile::DenseLong
        );
        if dense {
            d.update(b"/independent-seed-4096/G112/v1");
        }
        let diagonal = matches!(
            profile,
            Profile::Swift | Profile::Diagonal | Profile::D16 | Profile::DLong
        );
        let b = if matches!(
            profile,
            Profile::Dense8 | Profile::Wide8 | Profile::Swift | Profile::Diagonal | Profile::DLong
        ) {
            8
        } else {
            16
        };
        let lifted = matches!(profile, Profile::Lift | Profile::LiftShort);
        if lifted {
            d.update(b"/lift-cauchy/two/v2");
        }
        if profile == Profile::Swift {
            d.update(b"split-2048-v1");
        }
        if diagonal {
            d.update(b"additive/1-1-1-2/Dstar/fp2/mixed-b8/v1");
        }
        // The v4 label selects the two-anchor format with CST3 tree framing.
        // Keep the published single-anchor v3 domain separate.
        d.update(b"ColumnSwitch31/v4/wide32x16384/34-34/trace/terminal256/anchor2");
        d.update(P.to_le_bytes());
        d.update(F::NR.to_le_bytes());
        d.update(E::C.0.to_le_bytes());
        d.update(E::C.1.to_le_bytes());
        d.update([u8::from(merkle::b3()), u8::from(rs), b as u8]);
        for &l in &lengths {
            d.update((l as u32).to_le_bytes());
        }
        d.update(seed);
        for count in draws {
            d.update((count as u32).to_le_bytes());
        }
        for g in gates {
            d.update(g.to_le_bytes());
        }
        let id: Hash = d.finalize().into();
        let setup = |i: usize| {
            let mut t = Tape::new(b"cs31/v3/setup");
            t.absorb(0, &id);
            t.absorb(12, &[i as u8]);
            if dense {
                return Code::dense(i, &mut t, lengths[i], b);
            }
            if diagonal {
                return Code::diagonal(
                    i,
                    &mut t,
                    profile == Profile::Swift,
                    lengths[i],
                    if i == 0 { b } else { 8 },
                );
            }
            if profile == Profile::Hybrid && i > 0 {
                let c = Code::mixed(i, &mut t, lean, lengths[i], MIXED[i - 1]);
                assert_eq!((c.n(), c.k()), (lengths[i], K >> (i * 3)));
                return c;
            }
            let mut c = Code::wide(
                i,
                &mut t,
                lean,
                lengths[i],
                if rs {
                    None
                } else {
                    Some(if i == 0 { b } else { 16 })
                },
            );
            if lifted {
                c.lift();
            }
            assert_eq!((c.n(), c.k()), (lengths[i], K >> (i * 3)));
            c
        };
        let (head, tails) = rayon::join(
            || {
                if !rs {
                    Head::Paired(setup(0))
                } else if lean {
                    Head::Rs(Rs::verifier(lengths[0]))
                } else {
                    Head::Rs(Rs::new(lengths[0]))
                }
            },
            || (1..3usize).into_par_iter().map(setup).collect(),
        );
        Self {
            head,
            lengths,
            tails,
            id,
            draws,
            gates,
        }
    }
    pub fn id(&self) -> Hash {
        self.id
    }
    pub fn pp_bytes(&self) -> usize {
        (match &self.head {
            Head::Paired(c) => c.pp_bytes(),
            Head::Rs(c) => c.pp_bytes(),
        }) + self.tails.iter().map(Code::pp_bytes).sum::<usize>()
    }
    fn add(&self, i: usize, w: &mut [E], ids: &[usize], v: &[E]) {
        if i > 0 {
            self.tails[i - 1].fast_add(w, ids, v)
        } else {
            match &self.head {
                Head::Paired(c) => c.fast_add(w, ids, v),
                Head::Rs(c) => c.add_rows(w, ids, v),
            }
        }
    }
    /// Two anchors of 19 variables each: 5 row bits, then 14 column bits.
    fn anchor(&self, root: &Hash) -> Vec<E> {
        let mut t = Tape::new(b"cs31/v1/anchor");
        t.absorb(0, &self.id);
        t.absorb(1, root);
        t.vector(38)
    }
    fn transcript(&self, cm: &[u8], r: &[E], value: E) -> Tape {
        let mut t = Tape::new(b"cs31/v1/open");
        t.absorb(0, &self.id);
        t.absorb(1, cm);
        t.absorb(2, &bytes(r));
        t.absorb(3, &bytes(&[value]));
        t
    }
    pub fn commit(&self, input: &[u32], tm: &mut Timings) -> Option<Commitment> {
        if input.len() != N || input.iter().any(|&v| v >= P) {
            return None;
        }
        let mut packed = vec![F::ZERO; 32 * K];
        packed
            .par_chunks_mut(K)
            .zip(input.par_chunks_exact(2 * K))
            .for_each(|(row, v)| {
                for j in 0..K {
                    row[j] = F(v[j], v[j + K])
                }
            });
        let a = Instant::now();
        #[cfg(all(
            not(feature = "unfused"),
            target_arch = "x86_64",
            target_feature = "sha",
            target_feature = "ssse3"
        ))]
        let fused = match &self.head {
            Head::Rs(rs) => Tree::fused_head(rs, &packed),
            _ => None,
        };
        #[cfg(not(all(
            not(feature = "unfused"),
            target_arch = "x86_64",
            target_feature = "sha",
            target_feature = "ssse3"
        )))]
        let fused: Option<(Tree, u128)> = None;
        // On the fused path, encode_ns includes tree heights 0 through 3.
        // Use encode_ns + tree_ns for comparisons between schedules.
        let (tree, encode_ns) = fused.unwrap_or_else(|| {
            let encoded = match &self.head {
                Head::Paired(c) => c.head(&packed),
                Head::Rs(c) => c.head(&packed),
            };
            let ns = elapsed(a);
            (Tree::head(encoded), ns)
        });
        tm.encode_ns += encode_ns;
        tm.tree_ns += elapsed(a).saturating_sub(encode_ns);
        let h = self.anchor(&tree.root());
        let (v, v2) = rayon::join(|| eq(&h[5..19]), || eq(&h[24..38]));
        let (anchor_rows, anchor_rows2): (Vec<_>, Vec<_>) = packed
            .par_chunks_exact(K)
            .map(|row| {
                (
                    crate::project::dotp(row, &v),
                    crate::project::dotp(row, &v2),
                )
            })
            .unzip();
        let mut cm = [0; CM_BYTES];
        cm[..32].copy_from_slice(&tree.root());
        dot(&anchor_rows, &eq(&h[..5])).store_at(&mut cm[32..56]);
        dot(&anchor_rows2, &eq(&h[19..24])).store_at(&mut cm[56..80]);
        Some(Commitment {
            packed,
            tree,
            anchor_rows,
            anchor_rows2,
            cm,
            id: self.id,
        })
    }
}
fn bytes(x: &[E]) -> Vec<u8> {
    let mut b = Vec::with_capacity(x.len() * 24);
    for a in x {
        a.put(&mut b)
    }
    b
}
fn dot(a: &[E], b: &[E]) -> E {
    debug_assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ZERO, |s, (&x, &y)| s + x * y)
}
fn raw_value(a: &[E], b: &[E], r: &[E]) -> E {
    let weights = eq(&r[..6]);
    let mut v = E::ZERO;
    for j in 0..32 {
        let [l, h] = a[j].unpack(b[j]);
        v += l * weights[2 * j] + h * weights[2 * j + 1]
    }
    v
}
fn canonical(x: E) -> bool {
    [x.0, x.1, x.2].into_iter().all(|a| a.0 < P && a.1 < P)
}
/// Independent raw input evaluation, outside commit/open timers.
pub fn evaluate(input: &[u32], point: &[E]) -> Option<E> {
    if input.len() != N
        || input.iter().any(|&x| x >= P)
        || point.len() != 20
        || !point.iter().all(|&x| canonical(x))
    {
        return None;
    }
    let a = eq(&point[..6]);
    let b = eq(&point[6..]);
    Some(
        input
            .par_chunks_exact(K)
            .zip(a.par_iter())
            .map(|(row, &s)| {
                s * row
                    .iter()
                    .zip(&b)
                    .fold(E::ZERO, |v, (&x, &w)| v + w * F(x, 0))
            })
            .reduce(|| E::ZERO, |a, b| a + b),
    )
}
fn send(t: &mut Tape, out: &mut Vec<u8>, tag: u8, x: &[E]) {
    let off = out.len();
    for a in x {
        a.put(out)
    }
    t.absorb(tag, &out[off..])
}
fn recv(t: &mut Tape, src: &mut &[u8], tag: u8, n: usize) -> Option<Vec<E>> {
    let b = *src;
    let x = (0..n).map(|_| E::take(src)).collect::<Option<_>>()?;
    t.absorb(tag, &b[..24 * n]);
    Some(x)
}
fn queries(t: &mut Tape, n: usize, s: usize) -> Vec<usize> {
    (0..s).map(|_| t.index(n)).collect()
}
fn batch(t: &mut Tape, z: &[E], count: usize) -> Vec<E> {
    let omega = t.ext();
    let mut pow = omega;
    let mut a = Vec::with_capacity(count);
    for &v in &z[..27] {
        pow = pow * omega;
        a.push(v + pow)
    }
    a.push(omega);
    a.extend((28..count).map(|_| t.ext()));
    a
}
fn distinct(ids: &[usize]) -> Vec<usize> {
    let mut a = ids.to_vec();
    a.sort_unstable();
    a.dedup();
    a
}
fn short(out: &mut Vec<u8>, ix: &[usize], mut auth: &[u8]) {
    for _ in distinct(ix) {
        let u = E::take(&mut auth).unwrap();
        for _ in 1..8 {
            (E::take(&mut auth).unwrap() - u).put(out)
        }
    }
    out.extend_from_slice(auth)
}
impl Public {
    /// Opening releases the packed table once the projection has consumed
    /// it, so a commitment opens once; its bytes stay available.
    pub fn open(&self, c: &mut Commitment, r: &[E], value: E, tm: &mut Timings) -> Option<Vec<u8>> {
        if c.id != self.id || r.len() != 20 || !r.iter().all(|&x| canonical(x)) || !canonical(value)
        {
            return None;
        }
        if c.packed.len() != 32 * K {
            return None;
        }
        let mut t = self.transcript(&c.cm, r, value);
        let mut out = Vec::with_capacity(self.max_bytes() - CM_BYTES);
        let now = Instant::now();
        let h = self.anchor(&c.tree.root());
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
        let mut previous = None;
        for i in 0..2 {
            let st = &self.tails[i];
            let now = Instant::now();
            let matrix = st.tail(&x);
            tm.encode_ns += elapsed(now);
            let now = Instant::now();
            let next = Tree::tail(matrix);
            tm.tree_ns += elapsed(now);
            let root = next.root();
            out.extend(root);
            t.absorb(5, &root);
            let z = t.vector(SEEDS[i]);
            let now = Instant::now();
            let mask = fold::direction(&z, x.len());
            tm.direction_ns += elapsed(now);
            send(&mut t, &mut out, 24, &[fold::g3(&x, &mask)]);
            pow::write(&mut t, self.gates[i], &mut out, &mut tm.gates);
            let ids = queries(&mut t, self.lengths[i], self.draws[i]);
            let eta = batch(&mut t, &z, ids.len());
            out.extend(previous.as_ref().unwrap_or(&c.tree).open(&ids));
            let now = Instant::now();
            self.add(i, &mut w, &ids, &eta);
            tm.transpose_ns += elapsed(now);
            for j in 0..3 {
                let h = if j == 0 { mask.as_slice() } else { &[] };
                let g = fold::reply(&x, &w, h);
                if j == 0 {
                    send(&mut t, &mut out, 25, &g)
                } else {
                    send(&mut t, &mut out, 11, &g[..2])
                }
                fold::fold(&mut x, &mut w, h, t.ext());
            }
            previous = Some(next);
        }
        send(&mut t, &mut out, 8, &x);
        pow::write(&mut t, self.gates[2], &mut out, &mut tm.gates);
        let ids = queries(&mut t, self.lengths[2], self.draws[2]);
        let auth = previous?.open(&ids);
        short(&mut out, &ids, &auth);
        t.absorb(10, &auth);
        let eta = t.vector(ids.len());
        self.add(2, &mut w, &ids, &eta);
        for _ in 0..8 {
            send(&mut t, &mut out, 11, &fold::reply(&x, &w, &[])[..2]);
            fold::fold(&mut x, &mut w, &[], t.ext())
        }
        Some(out)
    }
}
fn read_root(src: &mut &[u8]) -> Option<Hash> {
    let (a, b) = src.split_at_checked(32)?;
    *src = b;
    a.try_into().ok()
}
fn update(v: E, g: &[E], cubic: E, t: E) -> E {
    let (a, c, d) = (g[0], g[1], g.get(2).copied().unwrap_or(E::ZERO));
    let b = v - a - a - c - cubic - d;
    a + t * (b + t * (c + t * (cubic + t * d)))
}
fn authenticate(
    n: usize,
    root: Hash,
    i: usize,
    ids: &[usize],
    weights: &[E],
    src: &mut &[u8],
) -> Option<Vec<E>> {
    let data = merkle::verify(root, n, if i == 0 { 256 } else { 192 }, ids, src)?;
    project_inputs(data, i, weights)
}
fn project_inputs(data: Vec<&[u8]>, i: usize, weights: &[E]) -> Option<Vec<E>> {
    data.into_iter()
        .map(|mut row| {
            let mut acc = E::ZERO;
            for &a in weights {
                acc += if i == 0 {
                    a * F::take(&mut row)?
                } else {
                    a * E::take(&mut row)?
                }
            }
            row.is_empty().then_some(acc)
        })
        .collect()
}
impl Public {
    /// Worst-case byte cap, including the commitment and excluding the statement.
    pub fn max_bytes(&self) -> usize {
        // 9,360 bytes for one anchor; the second adds 24 bytes to the
        // commitment and 32 more row claims.
        let mut size = 9360 + 24 + 32 * 24;
        for (i, &s) in self.draws.iter().enumerate() {
            let h = self.lengths[i].ilog2();
            let occupied = (0..h).map(|j| s.min(1usize << j)).sum::<usize>();
            size += s * [256, 192, 168][i] + 32 * (1 + occupied - s)
        }
        size
    }
    pub fn verify(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        // Mixed rows on an RS mother evaluate fastest through the doubling
        // table of eval_batch (mode 0); the paired tails use the AVX2 path.
        let mode = if self.tails[1].full_mother() { 0 } else { 3 };
        self.check::<false>(cm, r, value, proof, mode, &mut [0; 5]) == Some(true)
    }
    /// Optional latency path. Same wire and transcript as verify(), using the
    /// current Rayon pool to overlap all three hash checks with row evaluation.
    pub fn verify_parallel(&self, cm: &[u8], r: &[E], value: E, proof: &[u8]) -> bool {
        self.check::<false>(cm, r, value, proof, 4, &mut [0; 5]) == Some(true)
    }
    /// Diagnostic timings: terminal reconstruction followed by the three batches.
    /// Modes only switch equivalent arithmetic paths. No proof-dependent configuration.
    pub fn timed_verify(
        &self,
        cm: &[u8],
        r: &[E],
        value: E,
        proof: &[u8],
        mode: u8,
        ns: &mut [u128; 5],
    ) -> bool {
        self.check::<true>(cm, r, value, proof, mode, ns) == Some(true)
    }
    fn check<const PROFILE: bool>(
        &self,
        cm: &[u8],
        r: &[E],
        value: E,
        mut src: &[u8],
        mode: u8,
        ns: &mut [u128; 5],
    ) -> Option<bool> {
        if r.len() != 20
            || !r.iter().all(|&x| canonical(x))
            || !canonical(value)
            || cm.len() != CM_BYTES
            || src.len() > self.max_bytes() - CM_BYTES
        {
            return None;
        }
        let mut root = cm[..32].try_into().ok()?;
        let v = E::take(&mut &cm[32..56])?;
        let v2 = E::take(&mut &cm[56..80])?;
        let anchor = self.anchor(&root);
        let mut t = self.transcript(cm, r, value);
        let a = recv(&mut t, &mut src, 21, 128)?;
        if raw_value(&a[..32], &a[32..64], r) != value
            || dot(&a[64..96], &eq(&anchor[..5])) != v
            || dot(&a[96..128], &eq(&anchor[19..24])) != v2
        {
            return None;
        }
        let mut weights = t.vector(32);
        let beta = t.vector(4);
        let mut nu = (0..4).fold(E::ZERO, |s, j| {
            s + beta[j] * dot(&a[j * 32..j * 32 + 32], &weights)
        });
        let mut challenges = Vec::<E>::with_capacity(14);
        let mut terms = vec![];
        let mut pending = Vec::new();
        for i in 0..2 {
            let next = read_root(&mut src)?;
            t.absorb(5, &next);
            let z = t.vector(SEEDS[i]);
            let cubic = recv(&mut t, &mut src, 24, 1)?[0];
            pow::read(&mut t, self.gates[i], &mut src)?;
            let ids = queries(&mut t, self.lengths[i], self.draws[i]);
            let eta = batch(&mut t, &z, ids.len());
            let y = if mode == 4 {
                let auth = merkle::Pending::plan(
                    root,
                    self.lengths[i],
                    if i == 0 { 256 } else { 192 },
                    &ids,
                    &mut src,
                )?;
                let y = project_inputs(auth.projected_inputs(&ids)?, i, &weights)?;
                pending.push(auth);
                y
            } else {
                authenticate(self.lengths[i], root, i, &ids, &weights, &mut src)?
            };
            nu += dot(&y, &eta);
            terms.push((ids, eta, z));
            for j in 0..3 {
                let g = if j == 0 {
                    recv(&mut t, &mut src, 25, 3)?
                } else {
                    recv(&mut t, &mut src, 11, 2)?
                };
                let a = t.ext();
                challenges.push(a);
                nu = update(nu, &g, if j == 0 { cubic } else { E::ZERO }, a);
            }
            weights = eq(&challenges[i * 3..]);
            root = next;
        }
        let end = recv(&mut t, &mut src, 8, 256)?;
        pow::read(&mut t, self.gates[2], &mut src)?;
        let ids = queries(&mut t, self.lengths[2], self.draws[2]);
        // The remaining bytes consist of this multiproof, then eight pairs.
        let auth_len = src.len().checked_sub(16 * 24)?;
        let (mut wire, suffix) = src.split_at(auth_len);
        src = suffix;
        let mut frame = Vec::with_capacity(auth_len + 24 * ids.len());
        let tm = PROFILE.then(Instant::now);
        let mut rows = Vec::new();
        let unique = distinct(&ids);
        if mode == 4 {
            rows = unique
                .par_iter()
                .map(|&j| (j, self.tails[1].terminal_row::<256>(j)))
                .collect();
        }
        for (index, j) in unique.into_iter().enumerate() {
            let mut first = if mode == 4 {
                end.iter()
                    .zip(&rows[index].1)
                    .fold(E::ZERO, |s, (&x, &y)| s + x * y)
            } else if mode == 3 {
                let row = self.tails[1].terminal_row::<256>(j);
                let dot = end.iter().zip(row).fold(E::ZERO, |s, (&x, y)| s + x * y);
                rows.push((j, row));
                dot
            } else {
                self.tails[1].terminal::<256>(j, &end)
            };
            let mut delta = [E::ZERO; 7];
            for (d, &weight) in delta.iter_mut().zip(&weights[1..]) {
                *d = E::take(&mut wire)?;
                first -= weight * *d
            }
            first.put(&mut frame);
            for d in delta {
                (first + d).put(&mut frame)
            }
        }
        if let Some(t) = tm {
            ns[0] += elapsed(t);
        }
        frame.extend_from_slice(wire);
        let mut full = frame.as_slice();
        let vals = if mode == 4 {
            let auth = merkle::Pending::plan(root, self.lengths[2], 192, &ids, &mut full)?;
            let y = project_inputs(auth.projected_inputs(&ids)?, 3, &weights)?;
            pending.push(auth);
            y
        } else {
            authenticate(self.lengths[2], root, 3, &ids, &weights, &mut full)?
        };
        if !full.is_empty() {
            return None;
        }
        t.absorb(10, &frame);
        let eta = t.vector(ids.len());
        nu += dot(&vals, &eta);
        terms.push((ids, eta, vec![]));
        for _ in 0..8 {
            let g = recv(&mut t, &mut src, 11, 2)?;
            let a = t.ext();
            challenges.push(a);
            nu = update(nu, &g, E::ZERO, a)
        }
        if !src.is_empty() {
            return None;
        }
        let conj: Vec<_> = r[6..].iter().map(|x| x.inv_frob()).collect();
        let mut w = beta[0] * fold::eq_eval(&r[6..], &challenges)
            + beta[1] * fold::eq_eval(&conj, &challenges)
            + beta[2] * fold::eq_eval(&anchor[5..19], &challenges)
            + beta[3] * fold::eq_eval(&anchor[24..38], &challenges);
        let batch_value = |i: usize| -> Option<E> {
            let (idx, eta, _) = &terms[i];
            let s = &challenges[3 * i..];
            let mut total = E::ZERO;
            if i == 0 {
                return Some(match &self.head {
                    Head::Paired(a) => a.direct_batch(idx, eta, s),
                    Head::Rs(c) => c.eval_batch(idx, eta, s),
                });
            } else if i == 2 && (mode == 3 || mode == 4) {
                let tensor = eq(s);
                for (&j, &a) in idx.iter().zip(eta) {
                    let row = &rows[rows.binary_search_by_key(&j, |x| x.0).ok()?].1;
                    total += a * tensor
                        .iter()
                        .zip(row)
                        .fold(E::ZERO, |z, (&u, &x)| z + u * x);
                }
            } else {
                total = self.tails[i - 1].selected(idx, eta, s, if mode == 4 { 3 } else { mode })
            }
            Some(total)
        };
        if mode == 4 {
            if pending.len() != 3 {
                return None;
            }
            let (valid, evals) = rayon::join(
                || pending.par_iter().all(merkle::Pending::check),
                || {
                    (0..3usize)
                        .into_par_iter()
                        .map(batch_value)
                        .collect::<Option<Vec<_>>>()
                },
            );
            if !valid {
                return None;
            }
            for y in evals? {
                w += y;
            }
        } else {
            for i in 0..3 {
                let tm = PROFILE.then(Instant::now);
                w += batch_value(i)?;
                if let Some(t) = tm {
                    ns[i + 1] += elapsed(t);
                }
            }
        }
        for (i, (_, _, z)) in terms.iter().take(2).enumerate() {
            let s = &challenges[i * 3..];
            w += fold::dir_eval(z, s[0], &s[1..]);
        }
        Some(nu == dot(&end, &eq(&challenges[6..])) * w)
    }
}
