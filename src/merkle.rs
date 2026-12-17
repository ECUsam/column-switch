//! Address-bound binary SHA-256 multiproofs, version CST2.
//! Distinct opened leaves in ascending order, then nonpublic siblings by
//! increasing height and index. Only the digests and opened data are transmitted.

use crate::engine::workers;
use sha2::{Digest, Sha256};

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

#[derive(Clone, Copy)]
struct Spec {
    n: usize,
    width: usize,
}

impl Spec {
    #[inline]
    fn address(self, kind: u8, height: u8, index: usize) -> [u8; 30] {
        let mut a = [0u8; 30];
        a[..4].copy_from_slice(b"CST2");
        a[4] = kind;
        a[5] = height;
        a[6..14].copy_from_slice(&(self.n as u64).to_le_bytes());
        a[14..22].copy_from_slice(&(self.width as u64).to_le_bytes());
        a[22..].copy_from_slice(&(index as u64).to_le_bytes());
        a
    }

    fn leaf(self, index: usize, data: &[u8]) -> Hash {
        debug_assert_eq!(data.len(), self.width);
        if b3() {
            return b3parts(&[
                &self.address(0, 0, index),
                data,
                if self.width == 34 { &[0u8] } else { &[] },
            ]);
        }
        let mut h = Sha256::new()
            .chain_update(self.address(0, 0, index))
            .chain_update(data);
        if self.width == 34 {
            // The 64-byte preimage space is reserved for proof of work.
            h.update([0]);
        }
        h.finalize().into()
    }

    fn node(self, height: u8, index: usize, left: &Hash, right: &Hash) -> Hash {
        if b3() {
            return b3parts(&[&self.address(1, height, index), left, right]);
        }
        // Identical bytes with two implementations, selected for profiling only.
        static PORTABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *PORTABLE.get_or_init(|| std::env::var("COL_DIGEST").as_deref() != Ok("0")) {
            let mut node = [0u8; 94];
            node[..30].copy_from_slice(&self.address(1, height, index));
            node[30..62].copy_from_slice(left);
            node[62..].copy_from_slice(right);
            return Sha256::digest(node).into();
        }
        // SHA-256(header || left || right). Two standard padded blocks.
        let mut h = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let mut a = [0u8; 64];
        let mut b = [0u8; 64];
        a[..30].copy_from_slice(&self.address(1, height, index));
        a[30..62].copy_from_slice(left);
        a[62..].copy_from_slice(&right[..2]);
        b[..30].copy_from_slice(&right[2..]);
        b[30] = 0x80;
        b[56..].copy_from_slice(&(94u64 * 8).to_be_bytes());
        sha2::compress256(&mut h, &[a.into(), b.into()]);
        let mut out = [0u8; 32];
        for (bytes, w) in out.chunks_exact_mut(4).zip(h) {
            bytes.copy_from_slice(&w.to_be_bytes());
        }
        out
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

fn sorted(indices: &[usize], n: usize) -> Option<Vec<usize>> {
    if indices.is_empty() || indices.iter().any(|&i| i >= n) {
        return None;
    }
    let mut ids = indices.to_vec();
    ids.sort_unstable();
    ids.dedup();
    Some(ids)
}

pub struct Tree {
    width: usize,
    data: Vec<u8>,
    levels: Vec<Vec<Hash>>,
    root: Hash,
}

impl Tree {
    pub fn new(data: Vec<u8>, width: usize) -> Self {
        assert!(width > 0 && !data.is_empty() && data.len() % width == 0);
        let n = data.len() / width;
        let spec = Spec { n, width };
        let mut levels = vec![workers::hashes(n, |i| {
            spec.leaf(i, &data[i * width..(i + 1) * width])
        })];
        let mut height = 0u8;
        while levels.last().unwrap().len() > 1 {
            let lower = levels.last().unwrap();
            let upper = workers::hashes(lower.len().div_ceil(2), |i| {
                let right = lower
                    .get(2 * i + 1)
                    .copied()
                    .unwrap_or_else(|| spec.empty(height, 2 * i + 1));
                spec.node(height + 1, i, &lower[2 * i], &right)
            });
            levels.push(upper);
            height += 1;
        }
        let root = spec.bind(height, &levels.last().unwrap()[0]);
        Self {
            width,
            data,
            levels,
            root,
        }
    }

    pub fn root(&self) -> Hash {
        self.root
    }

    pub fn open(&self, indices: &[usize]) -> Vec<u8> {
        let mut ids = sorted(indices, self.levels[0].len()).expect("invalid prover query");
        let mut proof = Vec::with_capacity(ids.len() * self.width);
        for &i in &ids {
            proof.extend_from_slice(&self.data[i * self.width..(i + 1) * self.width]);
        }
        for level in &self.levels[..self.levels.len() - 1] {
            let mut parents = Vec::with_capacity(ids.len());
            let mut k = 0;
            while k < ids.len() {
                let i = ids[k];
                parents.push(i / 2);
                if ids.get(k + 1) == Some(&(i ^ 1)) {
                    k += 1;
                } else if let Some(sibling) = level.get(i ^ 1) {
                    proof.extend_from_slice(sibling);
                }
                k += 1;
            }
            ids = parents;
        }
        proof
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
    let ids = sorted(indices, n)?;
    let mut input = *proof;
    let leaves = take(&mut input, width.checked_mul(ids.len())?)?;
    let spec = Spec { n, width };
    let mut active: Vec<(usize, Hash)> = ids
        .iter()
        .copied()
        .zip(leaves.chunks_exact(width))
        .map(|(i, x)| (i, spec.leaf(i, x)))
        .collect();
    let mut height = 0u8;
    let mut len = n;
    while len > 1 {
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
                <[u8; 32]>::try_from(take(&mut input, 32)?).ok()?
            };
            let parent = if i % 2 == 0 {
                spec.node(height + 1, i / 2, &value, &sib)
            } else {
                spec.node(height + 1, i / 2, &sib, &value)
            };
            active[count] = (i / 2, parent);
            count += 1;
            k += 1;
        }
        active.truncate(count);
        len = len.div_ceil(2);
        height += 1;
    }
    if spec.bind(height, &active.first()?.1) != root {
        return None;
    }
    let opened: Vec<&[u8]> = indices
        .iter()
        .map(|i| {
            let off = ids.binary_search(i).ok()? * width;
            leaves.get(off..off + width)
        })
        .collect::<Option<_>>()?;
    *proof = input;
    Some(opened)
}

#[cfg(test)]
mod tests {
    use super::*;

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

    #[test]
    fn internal_hash_exact_bytes() {
        for i in 0..=255u8 {
            let x = [i; 32];
            let y = std::array::from_fn(|j| i.wrapping_add(j as u8));
            let spec = Spec {
                n: 1024,
                width: 256,
            };
            let expect: Hash = Sha256::new()
                .chain_update(spec.address(1, 1, i.into()))
                .chain_update(x)
                .chain_update(y)
                .finalize()
                .into();
            let expect = if b3() {
                let bytes = [&spec.address(1, 1, i.into())[..], &x[..], &y[..]].concat();
                *blake3::hash(&bytes).as_bytes()
            } else {
                expect
            };
            assert_eq!(spec.node(1, i.into(), &x, &y), expect);
        }
    }
    #[test]
    fn reference_root() {
        // Independent recursive Python hashlib implementation in address/check_root.py.
        for (n, w, want) in [
            (
                1,
                1,
                "34711dc99f2b8955dce7af8ab2d76583906a854cf7064068767093ed4649255c",
            ),
            (
                7,
                3,
                "bd497d9030df1296cea49c929a92e0a53a53f65943e9c26ed2c16003324a8c0a",
            ),
            (
                9,
                34,
                "93a5e4fa4a6ef1c1b6e6ced748a5ef2d184e511c6d72b2e9a75fb11392b88b4c",
            ),
            (
                29,
                256,
                "91fa1c49f2e3ad69b36970589da165820edbd995e4a3a119ad0ad292f8a147c7",
            ),
            (
                16,
                192,
                "015f7cc391a3d13db2ec0ca6a3a4c87f17906e028fca547be9036891cee2dc3d",
            ),
        ] {
            let tree = Tree::new((0..n * w).map(|x| x as u8).collect(), w);
            let got: String = tree.root().iter().map(|x| format!("{x:02x}")).collect();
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
                        if w == 34 {
                            b.push(0);
                        }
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
                assert_eq!(got, want);
            }
        }
    }

    #[test]
    fn different_addresses() {
        let s = Spec { n: 15, width: 33 };
        let z = [0; 32];
        assert_ne!(s.leaf(1, &[0; 33]), s.leaf(2, &[0; 33]));
        assert_ne!(s.node(1, 0, &z, &z), s.node(2, 0, &z, &z));
        assert_ne!(s.node(1, 0, &z, &z), s.node(1, 1, &z, &z));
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
