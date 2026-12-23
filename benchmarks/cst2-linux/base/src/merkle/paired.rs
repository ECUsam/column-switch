//! SHA-NI for independent pairs of chained compressions (CST3): two inputs
//! with their own chaining values and the same number of 64-byte blocks.
//! Combining independent chains here only changes the order of CPU work.
use super::{Cv, Hash, Spec};
use core::arch::x86_64::*;

// SHA-256 round constants, FIPS 180-4 section 4.2.2, in round order.
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

// Two chains of `blocks` raw 64-byte blocks each from their own chaining
// values. Isolate the fully unrolled rounds from Rayon's unrelated iterator
// code; this keeps the schedule words in registers even when building with LTO.
#[inline(never)]
fn compress2(init: &[[u32; 8]; 2], messages: &[&[u8]; 2], blocks: usize) -> [Hash; 2] {
    debug_assert!(messages.iter().all(|m| m.len() == 64 * blocks));
    // SAFETY: the module is compiled only for SHA + SSSE3 targets. The 16-byte
    // loads below use the four fixed offsets per complete 64-byte block. Both
    // transmuted vector types are plain values with every bit pattern valid.
    unsafe {
        // Register layout of the SHA-NI state: hi = (F, E, B, A), lo = (H, G, D, C).
        let mut hi = [_mm_setzero_si128(); 2];
        let mut lo = [_mm_setzero_si128(); 2];
        for lane in 0..2 {
            let s = &init[lane];
            hi[lane] = _mm_setr_epi32(s[5] as i32, s[4] as i32, s[1] as i32, s[0] as i32);
            lo[lane] = _mm_setr_epi32(s[7] as i32, s[6] as i32, s[3] as i32, s[2] as i32);
        }
        let be = _mm_setr_epi8(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);
        for block in 0..blocks {
            let save_hi = hi;
            let save_lo = lo;
            let mut queue = [[_mm_setzero_si128(); 4]; 2];
            macro_rules! words {
                ($lane:literal, $r:literal, $constant:expr) => {{
                    let s = &mut queue[$lane];
                    let j = $r % 4;
                    s[j] = if $r < 4 {
                        let p = messages[$lane].as_ptr().add(block * 64 + j * 16);
                        _mm_shuffle_epi8(_mm_loadu_si128(p.cast()), be)
                    } else {
                        let last = s[(j + 3) % 4];
                        let a = _mm_sha256msg1_epu32(s[j], s[(j + 1) % 4]);
                        let b = _mm_alignr_epi8::<4>(last, s[(j + 2) % 4]);
                        _mm_sha256msg2_epu32(_mm_add_epi32(a, b), last)
                    };
                    _mm_add_epi32(s[j], $constant)
                }};
            }
            macro_rules! step {
                ($r:literal) => {{
                    let k = _mm_loadu_si128(K.as_ptr().add(4 * $r).cast());
                    let left = words!(0, $r, k);
                    let right = words!(1, $r, k);
                    lo[0] = _mm_sha256rnds2_epu32(lo[0], hi[0], left);
                    lo[1] = _mm_sha256rnds2_epu32(lo[1], hi[1], right);
                    hi[0] = _mm_sha256rnds2_epu32(hi[0], lo[0], _mm_shuffle_epi32::<0x4e>(left));
                    hi[1] = _mm_sha256rnds2_epu32(hi[1], lo[1], _mm_shuffle_epi32::<0x4e>(right));
                }};
            }
            step!(0);
            step!(1);
            step!(2);
            step!(3);
            step!(4);
            step!(5);
            step!(6);
            step!(7);
            step!(8);
            step!(9);
            step!(10);
            step!(11);
            step!(12);
            step!(13);
            step!(14);
            step!(15);
            for lane in 0..2 {
                hi[lane] = _mm_add_epi32(hi[lane], save_hi[lane]);
                lo[lane] = _mm_add_epi32(lo[lane], save_lo[lane]);
            }
        }
        let out = _mm_setr_epi8(7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8);
        std::array::from_fn(|i| {
            core::mem::transmute::<[__m128i; 2], Hash>([
                _mm_shuffle_epi8(_mm_unpackhi_epi64(hi[i], lo[i]), out),
                _mm_shuffle_epi8(_mm_unpacklo_epi64(hi[i], lo[i]), out),
            ])
        })
    }
}

/// One level: consecutive pairs of `width`-byte inputs (whole blocks) under
/// the level's chaining value, in parallel. Rayon fills each allocation
/// once, avoiding a serial pass over every digest before workers start.
fn level(cv: Cv, width: usize, input: &[u8]) -> Vec<Hash> {
    use rayon::prelude::*;
    assert!(width % 64 == 0 && input.len() % (2 * width) == 0);
    let blocks = width / 64;
    input
        .par_chunks_exact(2 * width)
        .with_min_len(64)
        .enumerate()
        .map(|(i, src)| {
            let init = [cv.state(2 * i), cv.state(2 * i + 1)];
            compress2(&init, &[&src[..width], &src[width..]], blocks)
        })
        .collect::<Vec<[Hash; 2]>>()
        .into_flattened()
}

/// Full paired levels down to two or six entries, for a tree of at
/// least four leaves whose width is a multiple of 64 bytes.
pub(super) fn levels(spec: Spec, input: &[u8]) -> Vec<Vec<Hash>> {
    assert!(spec.width % 64 == 0 && spec.n >= 4 && (spec.n.is_power_of_two() || spec.n == 98304));
    above(spec, level(spec.level(0, 0), spec.width, input), 0)
}

// Build two SHA-NI chains at once, keeping the first three levels in 4 KiB
// of local scratch. Prefix indices are global, also across the three cosets.
#[cfg(not(feature = "unfused"))]
pub(super) fn head_strip(cvs: &[Cv; 4], base: usize, input: &[u8], dst: &mut [Hash]) {
    const STRIP: usize = 128;
    assert_eq!(input.len(), 256 * STRIP);
    assert_eq!(dst.len(), STRIP / 8);
    debug_assert_eq!(base % STRIP, 0);
    let mut scratch = [[0; 32]; STRIP];
    for (i, src) in input.chunks_exact(512).enumerate() {
        let j = base + 2 * i;
        let init = [cvs[0].state(j), cvs[0].state(j + 1)];
        let pair = compress2(&init, &[&src[..256], &src[256..]], 4);
        scratch[2 * i..2 * i + 2].copy_from_slice(&pair);
    }
    for h in 1..=3 {
        for i in 0..(STRIP >> (h + 1)) {
            let j = (base >> h) + 2 * i;
            let init = [cvs[h].state(j), cvs[h].state(j + 1)];
            let src = scratch[4 * i..4 * i + 4].as_flattened();
            let pair = compress2(&init, &[&src[..64], &src[64..]], 1);
            scratch[2 * i..2 * i + 2].copy_from_slice(&pair);
        }
    }
    dst.copy_from_slice(&scratch[..STRIP / 8]);
}

pub(super) fn above(spec: Spec, bottom: Vec<Hash>, height: usize) -> Vec<Vec<Hash>> {
    let mut layers = vec![bottom];
    while layers.last().unwrap().len() % 4 == 0 {
        let h = (height + layers.len()) as u8;
        let lower = layers.last().unwrap();
        layers.push(level(spec.level(1, h), 64, lower.as_flattened()));
    }
    layers
}

/// Fetch the next parent in proof order. A matched sibling belongs
/// to this parent, so it must not seed the next SHA lane.
#[cfg(any(test, not(feature = "legacy-path")))]
#[inline(always)]
fn parent(
    cv: Cv,
    live: usize,
    active: &[(usize, Hash)],
    at: &mut usize,
    input: &mut &[u8],
) -> Option<(usize, [Hash; 2])> {
    let (i, value) = active[*at];
    *at += 1;
    let other = i ^ 1;
    let sibling = if active.get(*at).map(|x| x.0) == Some(other) {
        *at += 1;
        active[*at - 1].1
    } else if other >= live {
        cv.spec.empty(cv.height - 1, other)
    } else {
        super::take(input, 32)?.try_into().ok()?
    };
    let mut block = [[0u8; 32]; 2];
    block[i & 1] = value;
    block[other & 1] = sibling;
    Some((i / 2, block))
}

/// Independent SHA lanes need not be adjacent in the tree. Seed each with
/// the absolute index, even when both parents require external siblings.
#[cfg(any(test, not(feature = "legacy-path")))]
pub(super) fn verify_binding(
    spec: Spec,
    ids: &[usize],
    leaves: &[u8],
    input: &mut &[u8],
) -> Option<Hash> {
    let width = spec.width;
    debug_assert!(!super::b3() && width > 0 && width % 64 == 0);
    let leaf = spec.level(0, 0);
    let mut active = Vec::with_capacity(ids.len());
    let mut chunks = leaves.chunks_exact(width);
    let mut pairs = ids.chunks_exact(2);
    for pair in &mut pairs {
        let (a, b) = (pair[0], pair[1]);
        let init = [leaf.state(a), leaf.state(b)];
        let [x, y] = compress2(&init, &[chunks.next()?, chunks.next()?], width / 64);
        active.push((a, x));
        active.push((b, y));
    }
    if let [id] = pairs.remainder() {
        active.push((*id, leaf.leaf(*id, chunks.next()?)));
    }

    let mut height = 0u8;
    let mut live = spec.n;
    while live > 1 {
        height += 1;
        let cv = spec.level(1, height);
        let (mut at, mut out) = (0, 0);
        // The write cursor never overtakes the read cursor. Reuse this
        // allocation through the entire reduction, including odd levels.
        while at < active.len() {
            let (a, left) = parent(cv, live, &active, &mut at, input)?;
            if at == active.len() {
                active[out] = (a, cv.node(a, &left[0], &left[1]));
                out += 1;
                break;
            }
            let (b, right) = parent(cv, live, &active, &mut at, input)?;
            let init = [cv.state(a), cv.state(b)];
            let [x, y] = compress2(&init, &[left.as_flattened(), right.as_flattened()], 1);
            active[out] = (a, x);
            active[out + 1] = (b, y);
            out += 2;
        }
        active.truncate(out);
        live = live.div_ceil(2);
    }
    Some(spec.bind(height, &active.first()?.1))
}

#[test]
fn sparse_proofs_match_single_chain() {
    if super::b3() {
        return;
    }
    // Includes partial right subtrees, repeated queries and odd frontiers.
    for (n, width) in [(1, 64), (9, 128), (96, 256), (129, 384), (257, 192)] {
        let spec = Spec { n, width };
        let data: Vec<_> = (0..n * width).map(|i| (i ^ (i >> 7)) as u8).collect();
        let tree = super::Tree::new(data, width);
        for count in 1..=n.min(40) {
            let mut q: Vec<_> = (0..count).map(|k| (k * 83 + count * 19) % n).collect();
            q.extend([0, n - 1, 0]);
            let ids = super::sorted(&q, n).unwrap();
            let proof = tree.open(&q);
            let (leaves, siblings) = proof.split_at(ids.len() * width);
            let mut auth = siblings.to_vec();
            auth.extend([17, 19, 23]);
            let mut a = auth.as_slice();
            let mut b = a;
            assert_eq!(
                super::single_binding(spec, &ids, leaves, &mut a),
                Some(tree.root())
            );
            assert_eq!(
                verify_binding(spec, &ids, leaves, &mut b),
                Some(tree.root())
            );
            assert_eq!(a, &[17, 19, 23]);
            assert_eq!(a, b);
            if !siblings.is_empty() {
                let cut = siblings.len() - 1;
                let mut bad = siblings.to_vec();
                bad[cut / 2] ^= 1;
                for stream in [&siblings[..cut], &bad] {
                    let mut cursor = stream;
                    assert!(super::verify_from_leaves(
                        tree.root(),
                        n,
                        width,
                        &q,
                        leaves,
                        &mut cursor
                    )
                    .is_none());
                    assert_eq!(cursor, stream);
                }
            }
        }
    }
}

#[test]
fn paired_chains_match_single_compressions() {
    for (n, width) in [
        (4, 128),
        (8, 192),
        (16, 256),
        (1024, 128),
        (1024, 192),
        (1024, 256),
    ] {
        let spec = Spec { n, width };
        let bytes: Vec<u8> = (0..n * width)
            .map(|i| (i.wrapping_mul(1879) ^ (i >> 8)) as u8)
            .collect();
        let layers = levels(spec, &bytes);
        assert_eq!(layers.len(), n.ilog2() as usize);
        for (h, layer) in layers.iter().enumerate() {
            assert_eq!(layer.len(), n >> h);
            for (i, item) in layer.iter().enumerate() {
                let expected = if h == 0 {
                    spec.level(0, 0).leaf(i, &bytes[i * width..(i + 1) * width])
                } else {
                    let below = &layers[h - 1];
                    spec.level(1, h as u8)
                        .node(i, &below[2 * i], &below[2 * i + 1])
                };
                assert_eq!(*item, expected, "n={n} width={width} h={h} i={i}");
            }
        }
    }
}
