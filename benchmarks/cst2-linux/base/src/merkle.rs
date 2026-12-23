//! Chained SHA-256 multiproofs, version CST3.
//! Distinct opened leaves in ascending order, then nonpublic siblings by
//! increasing height and index. Only the digests and opened data are transmitted.
//!
//! Every tree input is a pair (chaining value, fixed-length payload). The
//! chaining value of a level is SHA-256 of its 30-byte address with index
//! zero, read as eight big-endian words; the input's own chaining value XORs
//! its index into words 0 (low) and 1 (high). A 256-byte wide head leaf
//! costs four raw compressions, a 192-byte tail leaf three and a node one.
//! Empty stubs and the root binding use ordinary SHA-256 digests.

use crate::engine::workers;
use sha2::digest::generic_array::{typenum::U64, GenericArray};
use sha2::{compress256, Digest, Sha256};

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sha",
    target_feature = "ssse3"
))]
mod paired;

fn fast() -> bool {
    static FAST: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FAST.get_or_init(|| match std::env::var("CS_MERKLE").as_deref() {
        Ok("base") => false,
        Ok("single" | "fast") | Err(_) => true,
        _ => panic!("CS_MERKLE=base|single|fast"),
    })
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sha",
    target_feature = "ssse3"
))]
fn dual() -> bool {
    static DUAL: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *DUAL.get_or_init(|| std::env::var("CS_MERKLE").as_deref() != Ok("single"))
}

pub fn b3() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| match std::env::var("COL_HASH").as_deref() {
        Ok("blake3") => true,
        Ok("sha256") | Err(_) => false,
        _ => panic!("COL_HASH=sha256|blake3"),
    })
}
fn b3parts(parts: &[&[u8]]) -> Hash {
    let mut h = blake3::Hasher::new();
    for part in parts {
        h.update(part);
    }
    *h.finalize().as_bytes()
}
pub type Hash = [u8; 32];

fn words(d: Hash) -> [u32; 8] {
    std::array::from_fn(|i| u32::from_be_bytes(d[4 * i..4 * i + 4].try_into().unwrap()))
}
fn digest(s: [u32; 8]) -> Hash {
    let mut out = [0u8; 32];
    for (b, w) in out.chunks_exact_mut(4).zip(s) {
        b.copy_from_slice(&w.to_be_bytes());
    }
    out
}
#[inline(always)]
fn block(bytes: &[u8]) -> GenericArray<u8, U64> {
    debug_assert!(!bytes.is_empty() && bytes.len() <= 64);
    let mut b = [0u8; 64];
    b[..bytes.len()].copy_from_slice(bytes);
    b.into()
}

#[derive(Clone, Copy)]
struct Spec {
    n: usize,
    width: usize,
}

/// The chaining value shared by one level of one tree.
#[derive(Clone, Copy)]
struct Cv {
    spec: Spec,
    kind: u8,
    height: u8,
    words: [u32; 8],
}

impl Spec {
    #[inline]
    fn address(self, kind: u8, height: u8, index: usize) -> [u8; 30] {
        let mut a = [0u8; 30];
        a[..4].copy_from_slice(b"CST3");
        a[4] = kind;
        a[5] = height;
        a[6..14].copy_from_slice(&(self.n as u64).to_le_bytes());
        a[14..22].copy_from_slice(&(self.width as u64).to_le_bytes());
        a[22..].copy_from_slice(&(index as u64).to_le_bytes());
        a
    }

    /// One standard digest per level. Kind 0 is the leaf level, kind 1 a
    /// level of internal nodes at the given height.
    fn level(self, kind: u8, height: u8) -> Cv {
        debug_assert!(kind <= 1 && (kind == 1) == (height > 0));
        Cv {
            spec: self,
            kind,
            height,
            words: words(Sha256::digest(self.address(kind, height, 0)).into()),
        }
    }

    fn empty(self, height: u8, index: usize) -> Hash {
        // One addressed, childless stub for a whole empty subtree.
        if b3() {
            return b3parts(&[&self.address(2, height, index)]);
        }
        Sha256::digest(self.address(2, height, index)).into()
    }

    fn bind(self, height: u8, top: &Hash) -> Hash {
        if b3() {
            return b3parts(&[&self.address(3, height + 1, 0), top]);
        }
        Sha256::new()
            .chain_update(self.address(3, height + 1, 0))
            .chain_update(top)
            .finalize()
            .into()
    }
}

impl Cv {
    #[inline(always)]
    pub(super) fn state(self, index: usize) -> [u32; 8] {
        let mut s = self.words;
        s[0] ^= index as u32;
        s[1] ^= ((index as u64) >> 32) as u32;
        s
    }

    fn leaf(self, index: usize, data: &[u8]) -> Hash {
        debug_assert!(self.kind == 0 && data.len() == self.spec.width);
        if b3() {
            return b3parts(&[&self.spec.address(0, 0, index), data]);
        }
        let mut s = self.state(index);
        let mut chunks = data.chunks_exact(64);
        for chunk in &mut chunks {
            compress256(&mut s, &[block(chunk)]);
        }
        if !chunks.remainder().is_empty() {
            compress256(&mut s, &[block(chunks.remainder())]);
        }
        digest(s)
    }

    fn node(self, index: usize, left: &Hash, right: &Hash) -> Hash {
        debug_assert_eq!(self.kind, 1);
        if b3() {
            return b3parts(&[&self.spec.address(1, self.height, index), left, right]);
        }
        let mut s = self.state(index);
        let mut b = [0u8; 64];
        b[..32].copy_from_slice(left);
        b[32..].copy_from_slice(right);
        compress256(&mut s, &[b.into()]);
        digest(s)
    }
}

fn sorted(indices: &[usize], n: usize) -> Option<Vec<usize>> {
    if indices.is_empty() || indices.iter().any(|&i| i >= n) {
        return None;
    }
    let mut ids = indices.to_vec();
    ids.sort_unstable();
    ids.dedup();
    Some(ids)
}

enum Payload {
    Bytes(Vec<u8>),
    Head(Vec<[crate::field::F; 32]>),
    Tail(Vec<[crate::field::E; 8]>),
}
impl std::ops::Deref for Payload {
    type Target = [u8];
    fn deref(&self) -> &Self::Target {
        // All limbs are canonical u32 with repr(C) and no padding. Ownership
        // stays with the aligned allocation. Only a shared byte view is made.
        #[cfg(not(target_endian = "little"))]
        compile_error!("The zero-copy leaf views require little-endian limbs");
        const _: () = assert!(
            std::mem::size_of::<crate::field::F>() == 8
                && std::mem::size_of::<crate::field::E>() == 24
        );
        match self {
            Self::Bytes(v) => v,
            Self::Head(v) => unsafe {
                std::slice::from_raw_parts(v.as_ptr().cast(), v.len() * 256)
            },
            Self::Tail(v) => unsafe {
                std::slice::from_raw_parts(v.as_ptr().cast(), v.len() * 192)
            },
        }
    }
}
/// Stored digests start at this height. Siblings below it are recomputed
/// when a proof needs them, from the leaf payloads or, for a tree built from
/// streamed blocks that keeps no payload, from its stored leaf digests: a
/// few dozen compressions per query against 7 MiB of digests per head.
const STORED_FROM: usize = 3;

pub struct Tree {
    width: usize,
    n: usize,
    data: Option<Payload>,
    leaves: Option<Vec<Hash>>,
    /// Digests at heights STORED_FROM..=top.
    levels: Vec<Vec<Hash>>,
    root: Hash,
}

// A worker owns adjacent complete subtrees at every height. Compute a tile
// in a scratch buffer while its lower levels are still hot, then keep the
// heights from `from` upward in `kept[h - from]` and, when given, the leaf
// digests in `leaves`. The height and index in every hash are global, so
// the partition is invisible in the root and multiproof.
fn build_tiles(
    cvs: &[Cv],
    data: &[u8],
    first: usize,
    tile: usize,
    mut leaves: Option<&mut [Hash]>,
    from: usize,
    kept: &mut [&mut [Hash]],
) {
    let width = cvs[0].spec.width;
    let depth = tile.ilog2() as usize;
    let count = data.len() / width;
    // Height h of the tile starts at this scratch offset.
    let off = |h: usize| 2 * tile - 2 * (tile >> h);
    let mut scratch = vec![[0u8; 32]; 2 * tile];
    for offset in (0..count).step_by(tile) {
        let start = first + offset;
        let rows = &data[offset * width..(offset + tile) * width];
        for (j, (leaf, row)) in scratch[..tile]
            .iter_mut()
            .zip(rows.chunks_exact(width))
            .enumerate()
        {
            *leaf = cvs[0].leaf(start + j, row);
        }
        for h in 1..=depth {
            let (lower, upper) = scratch.split_at_mut(off(h));
            let src = &lower[off(h - 1)..];
            for (j, (parent, pair)) in upper[..tile >> h]
                .iter_mut()
                .zip(src.chunks_exact(2))
                .enumerate()
            {
                *parent = cvs[h].node((start >> h) + j, &pair[0], &pair[1]);
            }
        }
        if let Some(l) = leaves.as_mut() {
            l[offset..offset + tile].copy_from_slice(&scratch[..tile]);
        }
        for (h, level) in (from..=depth).zip(kept.iter_mut()) {
            level[offset >> h..(offset + tile) >> h]
                .copy_from_slice(&scratch[off(h)..off(h) + (tile >> h)]);
        }
    }
}

// Hash the m leaves of data, which sit at global leaf positions
// base..base+m of a tree with spec.n leaves. `kept[h - from]` has m >> h
// entries for heights from..=log2(tile); `leaves`, when given, has m entries.
fn tiled_into(
    spec: Spec,
    data: &[u8],
    base: usize,
    tile: usize,
    leaves: Option<&mut [Hash]>,
    from: usize,
    kept: &mut [&mut [Hash]],
) {
    let m = data.len() / spec.width;
    let depth = tile.ilog2() as usize;
    let tiles = m / tile;
    assert!(m.is_power_of_two() && base % tile == 0 && base + m <= spec.n && tile >= 2);
    assert_eq!(kept.len(), (depth + 1).saturating_sub(from));
    // Over-decompose across hybrid performance/efficiency cores.
    let span = tiles.div_ceil(8 * workers::count()) * tile;
    let cvs: Vec<Cv> = (0..=depth)
        .map(|h| spec.level(u8::from(h > 0), h as u8))
        .collect();
    // Split each level into disjoint aligned regions before spawning. This
    // works for arbitrary worker counts and needs no locks or unsafe access.
    let jobs = m.div_ceil(span);
    let mut leaf_parts: Vec<Option<&mut [Hash]>> = match leaves {
        Some(l) => l.chunks_mut(span).map(Some).collect(),
        None => (0..jobs).map(|_| None).collect(),
    };
    let mut kept_parts: Vec<Vec<&mut [Hash]>> =
        (0..jobs).map(|_| Vec::with_capacity(kept.len())).collect();
    for (i, level) in kept.iter_mut().enumerate() {
        let h = from + i;
        for (job, part) in kept_parts.iter_mut().zip(level.chunks_mut(span >> h)) {
            job.push(part);
        }
    }
    use rayon::prelude::*;
    leaf_parts
        .par_drain(..)
        .zip(kept_parts.par_drain(..))
        .enumerate()
        .for_each(|(i, (leaf, mut job))| {
            // build_tiles indexes data from leaf zero of its slice.
            let lo = i * span;
            let hi = (lo + span).min(m);
            let part = &data[lo * spec.width..hi * spec.width];
            build_tiles(&cvs, part, base + lo, tile, leaf, from, &mut job)
        });
}

// Heights STORED_FROM..=log2(tile) of m leaves, with the leaf digests only
// when asked.
fn tiled_levels(
    spec: Spec,
    data: &[u8],
    base: usize,
    keep_leaves: bool,
) -> (Option<Vec<Hash>>, Vec<Vec<Hash>>) {
    let m = data.len() / spec.width;
    let tile = m.min(1024);
    let depth = tile.ilog2() as usize;
    let mut leaves = keep_leaves.then(|| vec![[0; 32]; m]);
    let mut levels: Vec<Vec<Hash>> = (STORED_FROM..=depth)
        .map(|h| vec![[0; 32]; m >> h])
        .collect();
    let mut kept: Vec<&mut [Hash]> = levels.iter_mut().map(|l| l.as_mut_slice()).collect();
    tiled_into(
        spec,
        data,
        base,
        tile,
        leaves.as_deref_mut(),
        STORED_FROM,
        &mut kept,
    );
    (leaves, levels)
}

impl Tree {
    // Finish the high FFT directly into retained height-three digests.
    // The returned duration includes all of the work up to this boundary.
    #[cfg(all(
        not(feature = "unfused"),
        target_arch = "x86_64",
        target_feature = "sha",
        target_feature = "ssse3"
    ))]
    pub(crate) fn fused_head(
        rs: &crate::rs::Rs,
        input: &[crate::field::F],
    ) -> Option<(Self, u128)> {
        const _: () = assert!(STORED_FROM == 3);
        let n = rs.length();
        if !matches!(n, 98304 | 131072) || !fast() || !dual() || b3() {
            return None;
        }
        let start = std::time::Instant::now();
        let spec = Spec { n, width: 256 };
        let cvs: [Cv; 4] = std::array::from_fn(|h| spec.level(u8::from(h > 0), h as u8));
        let mut bottom = vec![[0; 32]; n >> STORED_FROM];
        let encoded = rs.head_with_subtrees(input, &mut bottom, |base, cols, dst| {
            // SAFETY: F is repr(C) over two u32 and the host is little endian.
            const _: () = assert!(std::mem::size_of::<[crate::field::F; 32]>() == 256);
            let bytes =
                unsafe { std::slice::from_raw_parts(cols.as_ptr().cast(), cols.len() * 256) };
            paired::head_strip(&cvs, base, bytes, dst);
        });
        let encoded_ns = start.elapsed().as_nanos();
        let layers = paired::above(spec, bottom, STORED_FROM);
        let (levels, root) = Self::finish(spec, layers, STORED_FROM as u8);
        Some((
            Self {
                width: 256,
                n,
                data: Some(Payload::Head(encoded)),
                leaves: None,
                levels,
                root,
            },
            encoded_ns,
        ))
    }

    pub fn head(data: Vec<[crate::field::F; 32]>) -> Self {
        Self::make(Payload::Head(data), 256, fast())
    }
    pub fn tail(data: Vec<[crate::field::E; 8]>) -> Self {
        Self::make(Payload::Tail(data), 192, fast())
    }
    pub fn new(data: Vec<u8>, width: usize) -> Self {
        Self::build(data, width, fast())
    }

    fn build(data: Vec<u8>, width: usize, tiled: bool) -> Self {
        Self::make(Payload::Bytes(data), width, tiled)
    }
    fn make(data: Payload, width: usize, tiled: bool) -> Self {
        assert!(width > 0 && !data.is_empty() && data.len() % width == 0);
        let n = data.len() / width;
        let spec = Spec { n, width };
        // The tiled build needs a tile of at least 2^STORED_FROM leaves.
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "sha",
            target_feature = "ssse3"
        ))]
        if tiled
            && (n.is_power_of_two() || n == 98304)
            && n >= 16
            && width % 64 == 0
            && dual()
            && !b3()
        {
            // Two independent chains per SHA-NI call; levels below
            // STORED_FROM are dropped once their parents exist.
            let mut all = paired::levels(spec, &data);
            all.drain(..STORED_FROM);
            let (levels, root) = Self::finish(spec, all, STORED_FROM as u8);
            return Self {
                width,
                n,
                data: Some(data),
                leaves: None,
                levels,
                root,
            };
        }
        let (levels, root) = if tiled && n.is_power_of_two() && n >= 1 << STORED_FROM && !b3() {
            // Digests below STORED_FROM never leave the tiles.
            let (_, levels) = tiled_levels(spec, &data, 0, false);
            Self::finish(spec, levels, STORED_FROM as u8)
        } else {
            let cv = spec.level(0, 0);
            let leaves = workers::hashes(n, |i| cv.leaf(i, &data[i * width..(i + 1) * width]));
            let (levels, root) = Self::finish(spec, vec![leaves], 0);
            (levels.into_iter().skip(STORED_FROM).collect(), root)
        };
        Self {
            width,
            n,
            data: Some(data),
            leaves: None,
            levels,
            root,
        }
    }

    // Complete the levels above the given ones, whose first entry has the
    // given height, and return all of them with the root.
    fn finish(spec: Spec, mut levels: Vec<Vec<Hash>>, base_height: u8) -> (Vec<Vec<Hash>>, Hash) {
        let mut height = base_height + (levels.len() - 1) as u8;
        while levels.last().unwrap().len() > 1 {
            let lower = levels.last().unwrap();
            let cv = spec.level(1, height + 1);
            let upper = workers::hashes(lower.len().div_ceil(2), |i| {
                let right = lower
                    .get(2 * i + 1)
                    .copied()
                    .unwrap_or_else(|| spec.empty(height, 2 * i + 1));
                cv.node(i, &lower[2 * i], &right)
            });
            levels.push(upper);
            height += 1;
        }
        let root = spec.bind(height, &levels.last().unwrap()[0]);
        (levels, root)
    }

    pub fn root(&self) -> Hash {
        self.root
    }

    /// Opened payloads come from the stored data.
    pub fn open(&self, indices: &[usize]) -> Vec<u8> {
        let data = self
            .data
            .as_ref()
            .expect("tree without payload needs open_with");
        self.open_with(indices, &|i| {
            data[i * self.width..(i + 1) * self.width].to_vec()
        })
    }

    /// Opened payloads (and, when no leaf digests are stored, the payloads
    /// behind the siblings below STORED_FROM) are supplied by `leaf`.
    pub fn open_with(
        &self,
        indices: &[usize],
        leaf: &(dyn Fn(usize) -> Vec<u8> + Sync),
    ) -> Vec<u8> {
        let mut ids = sorted(indices, self.n).expect("invalid prover query");
        let mut proof = Vec::with_capacity(ids.len() * self.width);
        for &i in &ids {
            let bytes = leaf(i);
            assert_eq!(bytes.len(), self.width);
            proof.extend_from_slice(&bytes);
        }
        let spec = Spec {
            n: self.n,
            width: self.width,
        };
        let cvs: Vec<Cv> = (0..STORED_FROM)
            .map(|h| spec.level(u8::from(h > 0), h as u8))
            .collect();
        let mut len = self.n;
        let mut h = 0;
        while len > 1 {
            let mut parents = Vec::with_capacity(ids.len());
            let mut needed = Vec::with_capacity(ids.len());
            let mut k = 0;
            while k < ids.len() {
                let i = ids[k];
                parents.push(i / 2);
                if ids.get(k + 1) == Some(&(i ^ 1)) {
                    k += 1;
                } else if (i ^ 1) < len {
                    needed.push(i ^ 1);
                }
                k += 1;
            }
            if h < STORED_FROM {
                // Below the stored heights: rebuild each sibling's subtree
                // from the leaves, in parallel when there are many.
                use rayon::prelude::*;
                let digests: Vec<Hash> = if needed.len() >= 8 {
                    needed
                        .par_iter()
                        .map(|&s| self.subtree(&cvs, h, s, leaf))
                        .collect()
                } else {
                    needed
                        .iter()
                        .map(|&s| self.subtree(&cvs, h, s, leaf))
                        .collect()
                };
                for d in digests {
                    proof.extend_from_slice(&d);
                }
            } else {
                let level = &self.levels[h - STORED_FROM];
                for &s in &needed {
                    proof.extend_from_slice(&level[s]);
                }
            }
            ids = parents;
            len = len.div_ceil(2);
            h += 1;
        }
        proof
    }

    // Digest of the node at (height, index), rebuilt from the leaves.
    fn subtree(
        &self,
        cvs: &[Cv],
        h: usize,
        i: usize,
        leaf: &(dyn Fn(usize) -> Vec<u8> + Sync),
    ) -> Hash {
        if i >= self.n.div_ceil(1 << h) {
            return cvs[0].spec.empty(h as u8, i);
        }
        if h == 0 {
            return match &self.leaves {
                Some(l) => l[i],
                None => cvs[0].leaf(i, &leaf(i)),
            };
        }
        let a = self.subtree(cvs, h - 1, 2 * i, leaf);
        let b = self.subtree(cvs, h - 1, 2 * i + 1, leaf);
        cvs[h].node(i, &a, &b)
    }
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let bytes = input.get(..n)?;
    *input = &input[n..];
    Some(bytes)
}

/// Only advance the cursor on success. The outer parser checks for trailing
/// bytes once all proof components have been consumed.
pub fn verify<'a>(
    root: Hash,
    n: usize,
    width: usize,
    indices: &[usize],
    proof: &mut &'a [u8],
) -> Option<Vec<&'a [u8]>> {
    if width == 0 {
        return None;
    }
    let ids = OpenIds::new(indices)?;
    let mut input = *proof;
    let leaves = take(&mut input, width.checked_mul(ids.len())?)?;
    let opened = ids.verify(root, n, width, leaves, &mut input)?;
    *proof = input;
    Some(opened)
}

/// Canonical leaves are supplied by the caller. Read only the sibling
/// digests from proof, leaving its cursor unchanged on any error.
#[allow(dead_code)]
pub(super) fn verify_from_leaves<'a>(
    root: Hash,
    n: usize,
    width: usize,
    indices: &[usize],
    leaves: &'a [u8],
    proof: &mut &[u8],
) -> Option<Vec<&'a [u8]>> {
    OpenIds::new(indices)?.verify(root, n, width, leaves, proof)
}

/// Share one sorted query set between frame sizing and authentication.
/// Borrow the original sequence to retain query order and multiplicity.
pub(super) struct OpenIds<'i> {
    sorted: Vec<usize>,
    orig: &'i [usize],
}

impl<'i> OpenIds<'i> {
    pub(super) fn new(indices: &'i [usize]) -> Option<Self> {
        Some(Self {
            sorted: sorted(indices, usize::MAX)?,
            orig: indices,
        })
    }

    pub(super) fn len(&self) -> usize {
        self.sorted.len()
    }

    pub(super) fn indices(&self) -> &[usize] {
        self.orig
    }

    pub(super) fn verify<'a>(
        &self,
        root: Hash,
        n: usize,
        width: usize,
        leaves: &'a [u8],
        proof: &mut &[u8],
    ) -> Option<Vec<&'a [u8]>> {
        if *self.sorted.last()? >= n
            || width == 0
            || leaves.len() != width.checked_mul(self.len())?
        {
            return None;
        }
        let mut input = *proof;
        let spec = Spec { n, width };
        if verify_binding(spec, &self.sorted, leaves, &mut input)? != root {
            return None;
        }
        let mut opened = Vec::with_capacity(self.indices().len());
        for i in self.indices() {
            let off = self.sorted.binary_search(i).ok()? * width;
            opened.push(leaves.get(off..off + width)?);
        }
        *proof = input;
        Some(opened)
    }
}

#[inline]
fn verify_binding(spec: Spec, ids: &[usize], leaves: &[u8], input: &mut &[u8]) -> Option<Hash> {
    #[cfg(all(
        not(feature = "legacy-path"),
        target_arch = "x86_64",
        target_feature = "sha",
        target_feature = "ssse3"
    ))]
    if spec.width % 64 == 0 && !b3() && fast() && dual() {
        return paired::verify_binding(spec, ids, leaves, input);
    }
    single_binding(spec, ids, leaves, input)
}

fn single_binding(spec: Spec, ids: &[usize], leaves: &[u8], input: &mut &[u8]) -> Option<Hash> {
    let Spec { n, width } = spec;
    let cv = spec.level(0, 0);
    let mut active: Vec<(usize, Hash)> = ids
        .iter()
        .copied()
        .zip(leaves.chunks_exact(width))
        .map(|(i, x)| (i, cv.leaf(i, x)))
        .collect();
    let mut height = 0u8;
    let mut len = n;
    while len > 1 {
        let cv = spec.level(1, height + 1);
        let mut count = 0;
        let mut k = 0;
        while k < active.len() {
            let (i, value) = active[k];
            let sib = if active.get(k + 1).map(|x| x.0) == Some(i ^ 1) {
                k += 1;
                active[k].1
            } else if (i ^ 1) >= len {
                spec.empty(height, i ^ 1)
            } else {
                <[u8; 32]>::try_from(take(input, 32)?).ok()?
            };
            let parent = if i % 2 == 0 {
                cv.node(i / 2, &value, &sib)
            } else {
                cv.node(i / 2, &sib, &value)
            };
            active[count] = (i / 2, parent);
            count += 1;
            k += 1;
        }
        active.truncate(count);
        len = len.div_ceil(2);
        height += 1;
    }
    Some(spec.bind(height, &active.first()?.1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_leaves_match_cursor_and_order() {
        let data: Vec<u8> = (0..64 * 32).map(|n| (17 * n + 3) as u8).collect();
        let tree = Tree::new(data, 64);
        let ids = [22, 2, 22, 31, 0];
        let proof = tree.open(&ids);
        let (leaves, auth) = proof.split_at(4 * 64);
        let mut stream = auth.to_vec();
        stream.extend_from_slice(&[11, 12, 13]);
        let mut cursor = stream.as_slice();
        let orig = cursor;
        for bad in [&leaves[..leaves.len() - 1], &proof[..leaves.len() + 1]] {
            assert!(verify_from_leaves(tree.root(), 32, 64, &ids, bad, &mut cursor).is_none());
            assert_eq!(cursor, orig);
        }
        let mut altered = leaves.to_vec();
        altered[9] ^= 1;
        assert!(verify_from_leaves(tree.root(), 32, 64, &ids, &altered, &mut cursor).is_none());
        assert_eq!(cursor, orig);
        let got = verify_from_leaves(tree.root(), 32, 64, &ids, leaves, &mut cursor).unwrap();
        assert_eq!(cursor, &[11, 12, 13]);
        let want = verify(tree.root(), 32, 64, &ids, &mut proof.as_slice()).unwrap();
        assert_eq!(got, want);
    }

    #[cfg(all(
        not(feature = "unfused"),
        target_arch = "x86_64",
        target_feature = "sha",
        target_feature = "ssse3"
    ))]
    #[test]
    fn fused_head_matches_all_digests_and_openings() {
        if !fast() || !dual() || b3() {
            return;
        }
        const K: usize = 1 << 14;
        let input: Vec<_> = (0..32 * K)
            .map(|i| {
                let x = (i as u32).wrapping_mul(0x9e3779b9) % crate::field::P;
                crate::field::F(x, crate::field::P - 1 - x)
            })
            .collect();
        for n in [6 * K, 8 * K] {
            let rs = crate::rs::Rs::new(n);
            let (a, _) = Tree::fused_head(&rs, &input).expect("native fused tree");
            let b = Tree::head(rs.head(&input));
            assert_eq!(a.root(), b.root());
            assert_eq!(a.data.as_deref(), b.data.as_deref());
            assert_eq!(a.levels, b.levels);
            for ids in [
                vec![0, 1, 7, 8, 127, 128, 129, 127],
                vec![n - 1, 2 * K - 1, 2 * K, 4 * K - 1, 4 * K, 0, n - 1],
                (0..93).map(|j| (j * 1777 + 13) % n).collect(),
            ] {
                let proof = a.open(&ids);
                assert_eq!(proof, b.open(&ids));
                let mut cursor = proof.as_slice();
                assert!(verify(a.root(), n, 256, &ids, &mut cursor).is_some() && cursor.is_empty());
            }
        }
    }

    // Independent length check counts parents having one queried real child
    // and one unqueried real child.
    fn expected(n: usize, width: usize, queries: &[usize]) -> usize {
        let mut selected = (0..n).map(|i| queries.contains(&i)).collect::<Vec<_>>();
        let mut bytes = selected.iter().filter(|x| **x).count() * width;
        while selected.len() > 1 {
            bytes += 32 * selected.chunks_exact(2).filter(|c| c[0] != c[1]).count();
            selected = selected.chunks(2).map(|s| s.contains(&true)).collect();
        }
        bytes
    }

    fn hex(h: &Hash) -> String {
        h.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn internal_hash_exact_bytes() {
        // Reference values from check_root_cst3.py (pure-Python compression).
        let spec = Spec {
            n: 1024,
            width: 256,
        };
        let cv = spec.level(1, 1);
        for (i, want) in [
            (
                0u8,
                "1b801e474c744adaaf5d97bd05efd7a1fcf4bd798afcadbb8221b04268549283",
            ),
            (
                7,
                "d185dd9ef263be7c8b81089dd1cb5c082d7e4c1ce5414615a38aad8192324840",
            ),
            (
                255,
                "da5bbd1f72970ca2b349fde68c641e2fc4112f83f7e696447d00ead3ede77d8e",
            ),
        ] {
            let x = [i; 32];
            let y = std::array::from_fn(|j| i.wrapping_add(j as u8));
            if b3() {
                let bytes = [&spec.address(1, 1, i.into())[..], &x[..], &y[..]].concat();
                assert_eq!(cv.node(i.into(), &x, &y), *blake3::hash(&bytes).as_bytes());
            } else {
                assert_eq!(hex(&cv.node(i.into(), &x, &y)), want);
            }
        }
        // Definitional check of the chaining value and the zero padding.
        if !b3() {
            let base = words(Sha256::digest(spec.address(0, 0, 0)).into());
            for (width, index) in [
                (1usize, 5usize),
                (64, 1 << 40),
                (65, 3),
                (128, 0),
                (192, 1023),
            ] {
                let s = Spec { n: 1024, width };
                let data: Vec<u8> = (0..width).map(|j| (j * 7 + index) as u8).collect();
                let mut st = words(Sha256::digest(s.address(0, 0, 0)).into());
                st[0] ^= index as u32;
                st[1] ^= (index >> 32) as u32;
                for chunk in data.chunks(64) {
                    let mut b = [0u8; 64];
                    b[..chunk.len()].copy_from_slice(chunk);
                    compress256(&mut st, &[b.into()]);
                }
                assert_eq!(s.level(0, 0).leaf(index, &data), digest(st));
                assert_ne!(s.level(0, 0).words, base);
            }
        }
    }

    #[test]
    fn tiled_tree_matches_all_levels_and_opening_bytes() {
        for (n, width) in [
            (1, 192),
            (16, 256),
            (1024, 192),
            (8192, 256),
            (8192, 192),
            (8192, 128),
            (1025, 256), // missing right child
            (512, 34),   // partial final block
        ] {
            let data: Vec<_> = (0..n * width)
                .map(|i| (i ^ (i >> 8) ^ (i >> 17)) as u8)
                .collect();
            let base = Tree::build(data.clone(), width, false);
            let fast = Tree::build(data, width, true);
            assert_eq!(base.root(), fast.root());
            assert_eq!(base.levels, fast.levels);
            let q = [n - 1, 0, n / 2, (n - 1) / 2, 0, 1023.min(n - 1)];
            let mut proof = fast.open(&q);
            assert_eq!(proof, base.open(&q));
            let mut input = proof.as_slice();
            assert!(verify(base.root(), n, width, &q, &mut input).is_some());
            assert!(input.is_empty());
            let last = proof.len() - 1;
            for i in [0, last] {
                proof[i] ^= 1;
                let mut input = proof.as_slice();
                assert!(verify(base.root(), n, width, &q, &mut input).is_none());
                assert_eq!(input.len(), proof.len());
                proof[i] ^= 1;
            }
            let mut short = &proof[..last];
            assert!(verify(fast.root(), n, width, &q, &mut short).is_none());
            assert_eq!(short.len(), last);
        }
    }

    #[test]
    fn reference_root() {
        // Independent recursive pure-Python implementation in check_root_cst3.py.
        for (n, w, want) in [
            (
                1,
                1,
                "48c5109be5eabff9dd671e506a637a0368406044cd60cec1b8d547a4e0506618",
            ),
            (
                7,
                3,
                "117700fc94497faa075eb333f5483981e15a37374d52a52392feb72373b445b8",
            ),
            (
                9,
                34,
                "7be0058684702505e7c6656b15a027ddfa8dd256431c954548c0d12e046705d9",
            ),
            (
                29,
                256,
                "bcebbf89248190d074083ac0a6769e34fffea4a51f8b70a4a51751c7e69f422e",
            ),
            (
                16,
                192,
                "b1bc9466888ae17420c78956a54fceb10f41ff44da2ff2fac88ebcfa0266f1fa",
            ),
        ] {
            let tree = Tree::new((0..n * w).map(|x| x as u8).collect(), w);
            if b3() {
                // Reference computation by recursion, using one-shot hashes.
                fn node(n: usize, w: usize, h: u8, i: usize) -> Hash {
                    let kind = if (i << h) >= n {
                        2
                    } else if h == 0 {
                        0
                    } else {
                        1
                    };
                    let mut b = Spec { n, width: w }.address(kind, h, i).to_vec();
                    if kind == 0 {
                        b.extend((i * w..i * w + w).map(|j| j as u8));
                    } else if kind == 1 {
                        b.extend(node(n, w, h - 1, 2 * i));
                        b.extend(node(n, w, h - 1, 2 * i + 1));
                    }
                    *blake3::hash(&b).as_bytes()
                }
                let depth = n.next_power_of_two().ilog2() as u8;
                let mut b = Spec { n, width: w }.address(3, depth + 1, 0).to_vec();
                b.extend(node(n, w, depth, 0));
                assert_eq!(tree.root(), *blake3::hash(&b).as_bytes());
            } else {
                assert_eq!(hex(&tree.root()), want);
            }
        }
    }

    #[test]
    fn different_addresses() {
        let s = Spec { n: 15, width: 33 };
        let z = [0; 32];
        let leaves = s.level(0, 0);
        assert_ne!(leaves.leaf(1, &[0; 33]), leaves.leaf(2, &[0; 33]));
        assert_ne!(s.level(1, 1).node(0, &z, &z), s.level(1, 2).node(0, &z, &z));
        assert_ne!(s.level(1, 1).node(0, &z, &z), s.level(1, 1).node(1, &z, &z));
        assert_ne!(
            s.level(1, 1).node(1, &z, &z),
            Spec { n: 16, ..s }.level(1, 1).node(1, &z, &z)
        );
        assert_ne!(s.empty(0, 15), s.empty(1, 15));
        assert_ne!(s.bind(4, &z), Spec { n: 16, ..s }.bind(4, &z));
        assert_ne!(s.bind(4, &z), Spec { width: 34, ..s }.bind(4, &z));
    }

    #[test]
    fn all_small_subsets_and_repeated_queries() {
        let width = 5;
        for n in 1..=9 {
            let data = (0..n * width).map(|i| i as u8).collect::<Vec<_>>();
            let tree = Tree::new(data.clone(), width);
            for mask in 1..(1 << n) {
                let mut q = (0..n)
                    .rev()
                    .filter(|i| (mask & (1 << i)) != 0)
                    .collect::<Vec<_>>();
                q.push(q[0]);
                let mut p = tree.open(&q);
                assert_eq!(p.len(), expected(n, width, &q));
                let mut short = &p[..p.len() - 1];
                assert!(verify(tree.root(), n, width, &q, &mut short).is_none());
                assert_eq!(short.len(), p.len() - 1);
                p.extend_from_slice(&[17, 23]);
                let mut src = p.as_slice();
                let got = verify(tree.root(), n, width, &q, &mut src).unwrap();
                assert_eq!(src, &[17, 23]);
                for (&i, v) in q.iter().zip(got.iter()) {
                    assert_eq!(*v, &data[i * width..(i + 1) * width]);
                }
            }
        }
    }

    #[test]
    fn corrupt_openings_and_invalid_queries() {
        let tree = Tree::new((0u8..77).collect(), 7);
        let q = [10, 1, 8, 1];
        let mut p = tree.open(&q);
        for i in 0..p.len() {
            p[i] ^= 1;
            assert!(verify(tree.root(), 11, 7, &q, &mut p.as_slice()).is_none());
            p[i] ^= 1;
        }
        for ids in [&[][..], &[11][..], &[usize::MAX][..]] {
            assert!(verify(tree.root(), 11, 7, ids, &mut p.as_slice()).is_none());
        }
        assert!(verify(tree.root(), 11, 0, &q, &mut p.as_slice()).is_none());
        assert!(verify(tree.root(), 11, usize::MAX, &q, &mut p.as_slice()).is_none());
        assert!(verify(tree.root(), 12, 7, &q, &mut p.as_slice()).is_none());
    }
}

/// A checked byte range, not yet authenticated. Internal to the verifier.
/// No caller may accept before checking every planned root on the same bytes.
pub(crate) struct Pending<'a> {
    root: Hash,
    length: usize,
    width: usize,
    bytes: &'a [u8],
    ids: Vec<usize>,
}
impl<'a> Pending<'a> {
    pub(crate) fn plan(
        root: Hash,
        n: usize,
        width: usize,
        indices: &[usize],
        src: &mut &'a [u8],
    ) -> Option<Self> {
        if !n.is_power_of_two() || width == 0 {
            return None;
        }
        let ids = sorted(indices, n)?;
        // Each distinct leaf adds all ancestors below its LCA with its
        // immediate predecessor. The first one has log2(n) ancestors.
        let mut occupied = n.ilog2() as usize;
        for pair in ids.windows(2) {
            occupied += (pair[0] ^ pair[1]).ilog2() as usize;
        }
        let siblings = (1 + occupied).checked_sub(ids.len())?;
        let len = ids
            .len()
            .checked_mul(width)?
            .checked_add(siblings.checked_mul(32)?)?;
        let bytes = take(src, len)?;
        Some(Self {
            root,
            length: n,
            width,
            bytes,
            ids,
        })
    }
    pub(crate) fn projected_inputs(&self, indices: &[usize]) -> Option<Vec<&'a [u8]>> {
        indices
            .iter()
            .map(|x| {
                let begin = self.ids.binary_search(x).ok()? * self.width;
                self.bytes.get(begin..begin + self.width)
            })
            .collect()
    }
    pub(crate) fn check(&self) -> bool {
        let mut input = self.bytes;
        verify(self.root, self.length, self.width, &self.ids, &mut input).is_some()
            && input.is_empty()
    }
}
#[cfg(test)]
mod pending_tests {
    use super::*;
    #[test]
    fn exact_sibling_counts_and_binding() {
        for len in [1usize, 2, 4, 8, 64, 1024] {
            let x = Tree::new((0..len * 128).map(|i| i as u8).collect(), 128);
            for ids in [
                vec![0, 0],
                vec![len - 1, 0, len / 2, 0, len - 1],
                (0..len).step_by(3).collect(),
                (0..len).collect(),
            ] {
                let bytes = x.open(&ids);
                let mut input = &bytes[..];
                let p = Pending::plan(x.root(), len, 128, &ids, &mut input).unwrap();
                assert!(input.is_empty() && p.check());
                assert_eq!(
                    p.projected_inputs(&ids),
                    verify(x.root(), len, 128, &ids, &mut &bytes[..])
                );
                let mut wrong = bytes.clone();
                let end = wrong.len() - 1;
                wrong[end] ^= 1;
                assert!(!Pending::plan(x.root(), len, 128, &ids, &mut &wrong[..])
                    .unwrap()
                    .check());
                assert!(Pending::plan(x.root(), len, 128, &ids, &mut &bytes[..end]).is_none());
            }
        }
    }
}
