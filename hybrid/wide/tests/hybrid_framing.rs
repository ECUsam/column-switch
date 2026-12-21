//! Replay a Hybrid proof with its witness. Only field arithmetic and the public
//! proving API are shared with the implementation. This checks interoperability,
//! not a security property of SHA-256 or TurboSHAKE.
use column_switch31::{
    evaluate,
    field::{E, F, P},
    Profile, Public, Timings, N,
};
use sha2::{compress256, Digest, Sha256};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Sha3_256, TurboShake128, TurboShake128Core,
};
use std::collections::{BTreeMap, BTreeSet};

const LENGTH: [usize; 3] = [65536, 32768, 8192];
const DRAWS: [usize; 3] = [108, 41, 32];
const GATES: [u64; 3] = [8083118338527113, 4047105660233115, 13428962011874402];
type Hash = [u8; 32];

// Fresh XOF over literal bytes on each frame boundary. This path does not
// use spongefish, cloned sponge states, Tape, or its rejection sampler.
struct Prefix(Vec<u8>);
impl Prefix {
    fn new(domain: &[u8], id: &Hash) -> Self {
        let mut bytes = Sha3_256::digest(domain).to_vec();
        bytes.resize(168, 0);
        let mut p = Self(bytes);
        p.frame(0, id);
        p
    }
    fn frame(&mut self, tag: u8, data: &[u8]) {
        self.0.push(tag);
        self.0.extend((data.len() as u64).to_le_bytes());
        self.0.extend(data);
    }
    fn stream(&self) -> impl XofReader {
        let mut h = TurboShake128::from_core(TurboShake128Core::new(0x1f));
        h.update(&self.0);
        h.finalize_xof()
    }
    fn elements(&self, count: usize) -> Vec<E> {
        let mut xof = self.stream();
        (0..count).map(|_| ext(&mut xof)).collect()
    }
}
fn word(r: &mut impl XofReader) -> u32 {
    let mut b = [0; 4];
    r.read(&mut b);
    u32::from_le_bytes(b)
}
fn base(r: &mut impl XofReader) -> F {
    let mut limb = || loop {
        let v = word(r) & 0x7fff_ffff;
        if v < P {
            break v;
        }
    };
    F(limb(), limb())
}
fn ext(r: &mut impl XofReader) -> E {
    E(base(r), base(r), base(r))
}
fn encode(xs: &[E]) -> Vec<u8> {
    xs.iter()
        .flat_map(|&E(F(a, b), F(c, d), F(e, f))| [a, b, c, d, e, f])
        .flat_map(u32::to_le_bytes)
        .collect()
}
fn take<'a>(src: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (bytes, rest) = src.split_at(n);
    *src = rest;
    bytes
}
fn decode(bytes: &[u8]) -> Vec<E> {
    assert_eq!(bytes.len() % 24, 0);
    bytes
        .chunks_exact(24)
        .map(|v| {
            let [a, b, c, d, e, f] = std::array::from_fn(|i| {
                let x = u32::from_le_bytes(v[i * 4..i * 4 + 4].try_into().unwrap());
                assert!(x < P);
                x
            });
            E(F(a, b), F(c, d), F(e, f))
        })
        .collect()
}
fn dot(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ZERO, |s, (&a, &b)| s + a * b)
}
fn chi(t: &[E]) -> Vec<E> {
    t.iter().fold(vec![E::ONE], |v, &s| {
        v.into_iter()
            .flat_map(|x| [x * (E::ONE - s), x * s])
            .collect()
    })
}

// Evaluate D_i[j,*] directly, with no FFT, cached taps, or transposed kernels.
fn row(id: &Hash, i: usize, j: usize) -> Vec<F> {
    let n = LENGTH[i];
    let mut out = vec![F::ZERO; 16384 >> (3 * i)];
    let mut accumulate = |index: usize, mut weight: F| {
        let root = F::from_u32(F::GEN).pow((P as u64 - 1) / n as u64 * index as u64);
        for v in &mut out {
            *v = *v + weight;
            weight = weight * root;
        }
    };
    if i == 0 {
        accumulate(j, F::ONE);
    } else {
        let mut k = Prefix::new(b"cs31/v3/setup", id);
        k.frame(12, &[i as u8]);
        k.frame(14, &(j as u32).to_le_bytes());
        let mut r = k.stream();
        for _ in 0..[0, 19, 15][i] {
            accumulate(word(&mut r) as usize % n, base(&mut r));
        }
    }
    out
}

fn address(n: usize, width: usize, kind: u8, h: u8) -> Vec<u8> {
    let mut a = b"CST3".to_vec();
    a.extend([kind, h]);
    for v in [n, width, 0] {
        a.extend((v as u64).to_le_bytes());
    }
    a
}
fn compress(n: usize, width: usize, h: u8, j: usize, bytes: &[u8]) -> Hash {
    assert_eq!(bytes.len(), if h == 0 { width } else { 64 });
    let cv = Sha256::digest(address(n, width, u8::from(h != 0), h));
    let mut s =
        std::array::from_fn(|i| u32::from_be_bytes(cv[4 * i..4 * i + 4].try_into().unwrap()));
    s[0] ^= u32::try_from(j).unwrap(); // All positions are below 2^16.
    for chunk in bytes.chunks_exact(64) {
        compress256(&mut s, &[<[u8; 64]>::try_from(chunk).unwrap().into()]);
    }
    let mut hash = [0; 32];
    for (target, x) in hash.chunks_exact_mut(4).zip(s) {
        target.copy_from_slice(&x.to_be_bytes());
    }
    hash
}
// Multiproof frontier ordered by (height, index). The last tree commits
// to full 192-byte leaves even though only 168 bytes per opening are sent.
fn authenticate(
    i: usize,
    root: Hash,
    leaves: BTreeMap<usize, Vec<u8>>,
    src: &mut &[u8],
) -> Vec<u8> {
    let n = LENGTH[i];
    let width = [256, 192, 192][i];
    let mut frame = Vec::new();
    let mut level = BTreeMap::new();
    for (j, b) in leaves {
        level.insert(j, compress(n, width, 0, j, &b));
        frame.extend(b);
    }
    let height = n.ilog2() as u8;
    for h in 1..=height {
        let mut parents = BTreeMap::new();
        for j in level.keys().map(|j| j / 2).collect::<BTreeSet<_>>() {
            let mut children = Vec::with_capacity(64);
            for k in [2 * j, 2 * j + 1] {
                if let Some(hash) = level.get(&k) {
                    children.extend(hash);
                } else {
                    let sibling = take(src, 32);
                    frame.extend(sibling);
                    children.extend(sibling);
                }
            }
            parents.insert(j, compress(n, width, h, j, &children));
        }
        level = parents;
    }
    let mut msg = address(n, width, 3, height + 1);
    msg.extend(level[&0]);
    assert_eq!(Hash::from(Sha256::digest(msg)), root);
    frame
}

// Verify the sent polynomial by point evaluations, avoiding the optimized
// coefficient formulas. The value at one determines the missing linear term.
fn round(
    k: &mut Prefix,
    src: &mut &[u8],
    x: &mut Vec<E>,
    w: &mut Vec<E>,
    mask: Option<(&[E], E)>,
) -> E {
    let bytes = take(src, if mask.is_some() { 72 } else { 48 });
    k.frame(if mask.is_some() { 25 } else { 11 }, bytes);
    let coeff = decode(bytes);
    let m = x.len() / 2;
    let eval = |t: E| {
        let fold = |v: &[E], j: usize| v[j] * (E::ONE - t) + v[m + j] * t;
        let mut s = E::ZERO;
        for j in 0..m {
            let delta = mask.map_or(E::ZERO, |(h, _)| t * (E::ONE - t) * (h[j] + t * h[j + m]));
            s += fold(x, j) * (fold(w, j) + delta);
        }
        s
    };
    let a = coeff[0];
    let c = coeff[1];
    let d = mask.map_or(E::ZERO, |(_, d)| d);
    let e = coeff.get(2).copied().unwrap_or(E::ZERO);
    let b = dot(x, w) - a - a - c - d - e;
    for j in 0..=if mask.is_some() { 4 } else { 2 } {
        let t = E::from_u32(j);
        assert_eq!(eval(t), a + t * (b + t * (c + t * (d + t * e))));
    }
    let t = k.elements(1)[0];
    for j in 0..m {
        x[j] = x[j] * (E::ONE - t) + x[m + j] * t;
        w[j] = w[j] * (E::ONE - t) + w[m + j] * t;
        if let Some((h, _)) = mask {
            w[j] += t * (E::ONE - t) * (h[j] + t * h[j + m]);
        }
    }
    x.truncate(m);
    w.truncate(m);
    assert_eq!(dot(x, w), a + t * (b + t * (c + t * (d + t * e))));
    t
}

#[test]
fn replay_hybrid_bytes() {
    if std::env::var("COL_HASH").as_deref() == Ok("blake3") {
        return;
    }
    let pp = Public::new([91; 32], Profile::Hybrid);
    let id = pp.id();
    let input: Vec<u32> = (0..N)
        .map(|i| ((i as u64 + 91).pow(3) % P as u64) as u32)
        .collect();
    let point = Prefix::new(b"hybrid-framing-test", &id).elements(20);
    let y = evaluate(&input, &point).unwrap();
    let mut tm = Timings::default();
    let mut cm = pp.commit(&input, &mut tm).unwrap();
    let proof = pp.open(&mut cm, &point, y, &mut tm).unwrap();
    assert!(pp.verify(cm.bytes(), &point, y, &proof));
    let mut src = proof.as_slice();
    let mut root: Hash = cm.bytes()[..32].try_into().unwrap();
    let mut a = Prefix::new(b"cs31/v1/anchor", &id);
    a.frame(1, &root);
    let h = a.elements(38);
    let mut k = Prefix::new(b"cs31/v1/open", &id);
    k.frame(1, cm.bytes());
    k.frame(2, &encode(&point));
    k.frame(3, &encode(&[y]));
    let replies = take(&mut src, 128 * 24);
    k.frame(21, replies);
    let claims = decode(replies);
    let coins = k.elements(36);
    let (pi, beta) = coins.split_at(32);
    let f = chi(&point[6..]);
    let mut w = vec![E::ZERO; 16384];
    let mut x = w.clone();
    for (l, basis) in [
        f.clone(),
        f.iter().map(|s| s.inv_frob()).collect(),
        chi(&h[5..19]),
        chi(&h[24..]),
    ]
    .iter()
    .enumerate()
    {
        for (v, &c) in w.iter_mut().zip(basis) {
            *v += beta[l] * c;
        }
        for (j, rows) in input.chunks_exact(32768).enumerate() {
            let mut claim = E::ZERO;
            for t in 0..16384 {
                let packed = F(rows[t], rows[t + 16384]);
                claim += basis[t] * packed;
                if l == 0 {
                    x[t] += pi[j] * packed;
                }
            }
            assert_eq!(claims[32 * l + j], claim);
        }
    }
    let v1 = dot(&claims[64..96], &chi(&h[..5]));
    let v2 = dot(&claims[96..], &chi(&h[19..24]));
    assert_eq!(encode(&[v1, v2]), &cm.bytes()[32..]);
    let mut weights = pi.to_vec();
    for i in 0..3 {
        let mut z = Vec::new();
        let mut cubic = E::ZERO;
        let mut next = [0; 32];
        if i < 2 {
            next.copy_from_slice(take(&mut src, 32));
            k.frame(5, &next);
            z = k.elements(34);
            let early = take(&mut src, 24);
            k.frame(24, early);
            cubic = decode(early)[0];
        } else {
            let end = take(&mut src, 256 * 24);
            assert_eq!(encode(&x), end);
            k.frame(8, end);
        }
        let mut block = [0u8; 64];
        k.stream().read(&mut block[..32]);
        assert_eq!(block[..32], tm.gates[i].challenge);
        assert_eq!(proof.len() - src.len(), tm.gates[i].offset);
        block[32..40].copy_from_slice(take(&mut src, 8));
        let digest = Sha256::digest(block);
        assert!(u64::from_le_bytes(digest[..8].try_into().unwrap()) < GATES[i]);
        k.frame(9, &[&block[..40], digest.as_slice()].concat());
        let mut r = k.stream();
        let ids: Vec<_> = (0..DRAWS[i])
            .map(|_| word(&mut r) as usize % LENGTH[i])
            .collect();
        let mut rows = BTreeMap::new();
        let mut leaves = BTreeMap::new();
        for j in ids.iter().copied().collect::<BTreeSet<_>>() {
            let d = row(&id, i, j);
            let v = x.iter().zip(&d).fold(E::ZERO, |s, (&a, &b)| s + a * b);
            rows.insert(j, d);
            let leaf = match i {
                0 => take(&mut src, 256).to_vec(),
                1 => take(&mut src, 192).to_vec(),
                _ => {
                    let mut delta = vec![E::ZERO];
                    delta.extend(decode(take(&mut src, 168)));
                    let first = v - dot(&weights, &delta);
                    encode(&delta.into_iter().map(|d| first + d).collect::<Vec<_>>())
                }
            };
            let values = if i == 0 {
                leaf.chunks_exact(8)
                    .map(|b| E::from(F::take(&mut &b[..]).unwrap()))
                    .collect()
            } else {
                decode(&leaf)
            };
            assert_eq!(dot(&weights, &values), v);
            leaves.insert(j, leaf);
        }
        let auth = authenticate(i, root, leaves, &mut src);
        let eta = if i < 2 {
            let omega = ext(&mut r);
            let mut batch: Vec<_> = (0..27).map(|j| z[j] + omega.pow(j as u64 + 2)).collect();
            batch.push(omega);
            batch.extend((28..ids.len()).map(|_| ext(&mut r)));
            batch
        } else {
            k.frame(10, &auth);
            k.elements(ids.len())
        };
        // Authentication is deduplicated, but the linear combination is not.
        for (j, a) in ids.iter().zip(eta) {
            for (v, &b) in w.iter_mut().zip(&rows[j]) {
                *v += a * b;
            }
        }
        if i < 2 {
            let mut mask = vec![E::ZERO; x.len()];
            for (j, &s) in z.iter().enumerate() {
                let mut v = s.pow(j as u64 + 2);
                for m in &mut mask {
                    *m += v;
                    v = v * s;
                }
            }
            let t = round(&mut k, &mut src, &mut x, &mut w, Some((&mask, cubic)));
            let u = round(&mut k, &mut src, &mut x, &mut w, None);
            let v = round(&mut k, &mut src, &mut x, &mut w, None);
            weights = chi(&[t, u, v]);
            root = next;
        }
    }
    for _ in 0..8 {
        round(&mut k, &mut src, &mut x, &mut w, None);
    }
    assert_eq!(x.len(), 1);
    assert!(src.is_empty());
}
