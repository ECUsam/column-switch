//! Replay a complete rational opening from its witness and literal frames.
//! The transcript, proof-of-work receipts, Merkle paths, and fold checks
//! are independent of the implementation. This is an interoperability test.
use column_switch31::{
    field::{E, F, P},
    rational::Parameters,
    Timings, N,
};
use sha2::{compress256, Digest, Sha256};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Sha3_256, TurboShake128, TurboShake128Core,
};
use std::collections::{BTreeMap, BTreeSet};

const LARGE: bool = cfg!(feature = "large-tail");
const TERMS: usize = if LARGE { 360 } else { 272 };
const SIX: bool = cfg!(feature = "six");
const LENGTH: [usize; 2] = [
    if SIX { 98304 } else { 131072 },
    if LARGE { 32768 } else { 16384 },
];
const WIDTH: [usize; 2] = [256, 384];
const DRAWS: [usize; 2] = [if SIX { 84 } else { 72 }, if LARGE { 30 } else { 37 }];
const GATES: [u64; 2] = [8083118338527113, 4047105660233115];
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
fn limb(r: &mut impl XofReader) -> u32 {
    loop {
        let v = word(r) & 0x7fff_ffff;
        if v < P {
            return v;
        }
    }
}
fn base(r: &mut impl XofReader) -> F {
    F(limb(r), limb(r))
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
// Deliberately simple bit cursor, independent of the optimized eight-word path.
fn fields(src: &mut &[u8], bytes: usize) -> Vec<u8> {
    if cfg!(feature = "raw32") {
        return take(src, bytes).to_vec();
    }
    let n = bytes / 4;
    let data = take(src, (31 * n).div_ceil(8));
    let mut raw = vec![0u8; bytes];
    for bit in 0..31 * n {
        let offset = (bit / 31) * 32 + bit % 31;
        raw[offset / 8] |= ((data[bit / 8] >> (bit % 8)) & 1) << (offset % 8);
    }
    for bit in 31 * n..8 * data.len() {
        assert_eq!((data[bit / 8] >> (bit % 8)) & 1, 0);
    }
    raw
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
    s[0] ^= u32::try_from(j).unwrap(); // All positions are below 2^17.
    for chunk in bytes.chunks_exact(64) {
        compress256(&mut s, &[<[u8; 64]>::try_from(chunk).unwrap().into()]);
    }
    let mut hash = [0; 32];
    for (target, x) in hash.chunks_exact_mut(4).zip(s) {
        target.copy_from_slice(&x.to_be_bytes());
    }
    hash
}

// Read each distinct leaf once and consume the frontier in (height, index) order.
fn authenticate(i: usize, root: Hash, ids: &[usize], src: &mut &[u8]) -> BTreeMap<usize, Vec<u8>> {
    let n = LENGTH[i];
    let width = WIDTH[i];
    let leaves: BTreeMap<_, _> = ids
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|j| (j, fields(src, width)))
        .collect();
    let mut level = BTreeMap::new();
    for (&j, b) in &leaves {
        level.insert(j, compress(n, width, 0, j, b));
    }
    let height = n.next_power_of_two().ilog2() as u8;
    for h in 1..=height {
        let mut parents = BTreeMap::new();
        for j in level.keys().map(|j| j / 2).collect::<BTreeSet<_>>() {
            let mut children = Vec::with_capacity(64);
            for k in [2 * j, 2 * j + 1] {
                if let Some(hash) = level.get(&k) {
                    children.extend(hash);
                } else if k >= n.div_ceil(1usize << (h - 1)) {
                    let mut addr = address(n, width, 2, h - 1);
                    addr[22..].copy_from_slice(&(k as u64).to_le_bytes());
                    children.extend(Sha256::digest(addr));
                } else {
                    let sibling = take(src, 32);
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
    leaves
}

fn poly(bytes: &[u8]) -> Vec<F> {
    assert_eq!(bytes.len() % 4, 0);
    bytes
        .chunks_exact(4)
        .map(|b| {
            let a = u32::from_le_bytes(b.try_into().unwrap());
            assert!(a < P);
            F(a, 0)
        })
        .collect()
}

fn gate(
    k: &mut Prefix,
    src: &mut &[u8],
    size: usize,
    tm: &Timings,
    i: usize,
) -> (Vec<usize>, Vec<E>) {
    let receipt = &tm.gates[i];
    let mut block = [0u8; 64];
    k.stream().read(&mut block[..32]);
    assert_eq!(receipt.challenge, block[..32]);
    assert_eq!(receipt.threshold, GATES[i]);
    assert_eq!(receipt.offset, size - src.len());
    block[32..40].copy_from_slice(take(src, 8));
    assert_eq!(receipt.nonce.to_le_bytes(), block[32..40]);
    let digest = Sha256::digest(block);
    assert!(u64::from_le_bytes(digest[..8].try_into().unwrap()) < GATES[i]);
    k.frame(9, &[&block[..40], &digest[..]].concat());
    let mut r = k.stream();
    let ids = (0..DRAWS[i])
        .map(|_| loop {
            let j = word(&mut r) as usize % LENGTH[i].next_power_of_two();
            if j < LENGTH[i] {
                break j;
            }
        })
        .collect();
    let eta = if i == 0 {
        (0..DRAWS[0]).map(|_| ext(&mut r)).collect()
    } else {
        vec![]
    };
    (ids, eta)
}

// Evaluate the true inner product at the two endpoints, at -1, and at
// the XOF point. This checks both sent coefficients and the inferred one.
fn round(k: &mut Prefix, src: &mut &[u8], x: &mut Vec<E>, w: &mut Vec<E>) -> E {
    let bytes = &fields(src, 48);
    k.frame(11, bytes);
    let pair = decode(bytes);
    let (a, c) = (pair[0], pair[1]);
    let m = x.len() / 2;
    let b = dot(x, w) - a - a - c;
    assert_eq!(dot(&x[..m], &w[..m]), a);
    assert_eq!(dot(&x[m..], &w[m..]), a + b + c);
    let eval_neg = |v: &[E], j: usize| v[j] + v[j] - v[j + m];
    assert_eq!(
        (0..m).fold(E::ZERO, |s, j| s + eval_neg(x, j) * eval_neg(w, j)),
        a - b + c
    );
    let t = k.elements(1)[0];
    for j in 0..m {
        x[j] = x[j] * (E::ONE - t) + x[m + j] * t;
        w[j] = w[j] * (E::ONE - t) + w[m + j] * t;
    }
    x.truncate(m);
    w.truncate(m);
    assert_eq!(dot(x, w), a + t * (b + t * c));
    t
}

fn root_at(n: usize, j: usize) -> F {
    F(F::GEN, 0).pow((P as u64 - 1) / n as u64 * j as u64)
}

fn sample_zeta(k: &Prefix) -> E {
    let mut r = k.stream();
    loop {
        let z = ext(&mut r);
        let z2 = z.frob().frob();
        if z2 != z && z2.frob() != z {
            return z;
        }
    }
}

// Interpolate the one polynomial of degree < 6 over the prime field with
// L(zeta) = val, using Frobenius conjugates instead of basis elimination.
fn interpolate(zeta: E, val: E, y: F) -> E {
    let mut numerator = E::ONE;
    let mut denominator = E::ONE;
    let mut u = zeta;
    for _ in 1..6 {
        u = u.frob();
        numerator *= E::from(y) - u;
        denominator *= zeta - u;
    }
    // Invert via the degree-six norm, using only one prime-field inverse.
    let mut conjugate_product = E::ONE;
    let mut v = denominator;
    for _ in 1..6 {
        v = v.frob();
        conjugate_product *= v;
    }
    let norm = denominator * conjugate_product;
    assert_eq!(norm, E::from_u32(norm.0 .0));
    assert_ne!(norm, E::ZERO);
    let start = val * numerator * conjugate_product * norm.0.pow(P as u64 - 2);
    let mut sum = start;
    for _ in 1..6 {
        sum = sum.frob() + start;
    }
    sum
}

#[test]
fn replay_rational_bytes() {
    if std::env::var("COL_HASH").as_deref() == Ok("blake3") {
        return;
    }
    let seed = [93u8; 32];
    let pp = Parameters::new(seed);
    let mut name = if LARGE && SIX {
        b"CST2/rational/v3/rs-98304-32768/powers-359/2101/84-30/cosets".to_vec()
    } else if LARGE {
        b"CST2/rational/v3/rs-131072-32768/powers-359/2101/72-30/9+5".to_vec()
    } else if SIX {
        b"CST2/rational/v2/rs-98304-16384/powers-271/1837/84-37/cosets".to_vec()
    } else {
        b"CST2/rational/v2/rs-131072-16384/96x1024/powers-271/1837/72-37/9+5".to_vec()
    };
    name.extend(P.to_le_bytes());
    name.extend(seed);
    let id: Hash = Sha3_256::digest(name).into();
    let input: Vec<u32> = (0..N)
        .map(|i| ((i as u64 + 91).pow(3) % P as u64) as u32)
        .collect();
    let point = Prefix::new(b"rational-framing-test", &id).elements(20);
    let low = chi(&point[6..]);
    let raw: Vec<_> = input
        .chunks_exact(16384)
        .map(|row| {
            row.iter()
                .zip(&low)
                .fold(E::ZERO, |v, (&a, &w)| v + w * F(a, 0))
        })
        .collect();
    let y = dot(&chi(&point[..6]), &raw);
    let mut tm = Timings::default();
    let mut cm = pp.commit(&input, &mut tm).unwrap();
    let proof = pp.open(&mut cm, &point, y, &mut tm).unwrap();
    assert!(Parameters::verifier(seed).verify(cm.bytes(), &point, y, &proof));
    assert_eq!(tm.gates.len(), 2);
    assert_eq!(cm.bytes().len(), 80);
    let mut src = proof.as_slice();
    let root: Hash = cm.bytes()[..32].try_into().unwrap();
    let mut a = Prefix::new(b"cs31/v1/anchor", &id);
    a.frame(1, &root);
    let h = a.elements(38);
    let mut k = Prefix::new(b"cs31/v1/open", &id);
    k.frame(1, cm.bytes());
    k.frame(2, &encode(&point));
    k.frame(3, &encode(&[y]));
    let replies = &fields(&mut src, 128 * 24);
    k.frame(21, replies);
    let claims = decode(replies);
    let coins = k.elements(36);
    let (pi, beta) = coins.split_at(32);
    let f = low;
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

    let tail: Hash = take(&mut src, 32).try_into().unwrap();
    k.frame(5, &tail);
    let mut randomness = k.stream();
    // Exponentiation independently checks the implementation's row recurrence.
    let seeds: Vec<_> = (0..TERMS)
        .map(|_| (F(limb(&mut randomness), 0), F(limb(&mut randomness), 0)))
        .collect();
    let z: Vec<_> = (0..96)
        .flat_map(|i| seeds.iter().map(move |&(xi, b)| xi * b.pow(i)))
        .collect();
    let first = &fields(&mut src, 4 * (1023 + TERMS));
    let g1 = poly(first);
    k.frame(26, first);
    let (head_ids, eta) = gate(&mut k, &mut src, proof.len(), &tm, 0);
    let head = authenticate(0, root, &head_ids, &mut src);

    // The head leaves and their paths are on the wire, outside the XOF.
    // Repeated indices still receive independent batch coefficients.
    for (j, weight) in head_ids.into_iter().zip(eta) {
        let a = root_at(131072, if SIX { 4 * (j % 32768) + j / 32768 } else { j });
        let packed: Vec<_> = poly(&head[&j])
            .chunks_exact(2)
            .map(|v| E::from(F(v[0].0, v[1].0)))
            .collect();
        let mut power = F::ONE;
        let mut eval = E::ZERO;
        for (wi, &xi) in w.iter_mut().zip(&x) {
            *wi += weight * power;
            eval += xi * power;
            power *= a;
        }
        assert_eq!(eval, dot(&packed, pi));
    }
    let projection = x.clone();
    let mut folds: Vec<_> = (0..9)
        .map(|_| round(&mut k, &mut src, &mut x, &mut w))
        .collect();
    let h = &fields(&mut src, 32 * 24);
    assert_eq!(*h, encode(&x));
    k.frame(8, h);
    let zeta = sample_zeta(&k);
    let second = &fields(&mut src, 4 * 1184);
    let g2 = poly(second);
    k.frame(27, second);
    let (tail_ids, _) = gate(&mut k, &mut src, proof.len(), &tm, 1);
    let leaves = authenticate(1, tail, &tail_ids, &mut src);

    let theta = chi(&folds[4..9]);
    let lambda = chi(&folds[..4]);
    let h_eval = x.iter().rev().fold(E::ZERO, |s, &v| s * zeta + v);
    let parts: Vec<_> = (0..32)
        .map(|u| {
            g2.chunks_exact(32)
                .rev()
                .fold(E::ZERO, |s, block| s * zeta + E::from(block[u]))
        })
        .collect();
    assert_eq!(h_eval, dot(&theta, &parts));

    for (j, leaf) in leaves {
        let alpha = root_at(LENGTH[1], j);
        let eval = |p: &[F]| p.iter().rev().fold(F::ZERO, |s, &v| s * alpha + v);
        let limbs = poly(&leaf);
        let expected = limbs
            .iter()
            .zip(z.chunks_exact(TERMS))
            .fold(F::ZERO, |s, (&v, row)| s + v * eval(row));
        assert_eq!(eval(&g1), expected);
        // Check the exponent permutation against the original projection.
        let rows = decode(&leaf);
        for (block, &value) in projection.chunks_exact(1024).zip(&rows) {
            let mut result = E::ZERO;
            for v in (0..32).rev() {
                for u in (0..32).rev() {
                    result = result * alpha + block[u * 32 + v];
                }
            }
            assert_eq!(result, value);
        }
        let combined = dot(&lambda, &rows);
        assert_eq!(
            E::from(eval(&g2)),
            interpolate(zeta, combined, alpha.pow(32))
        );
    }
    for _ in 0..5 {
        folds.push(round(&mut k, &mut src, &mut x, &mut w));
    }
    assert_eq!(x, vec![dot(&projection, &chi(&folds))]);
    assert_eq!(w.len(), 1);
    assert!(src.is_empty());
}
