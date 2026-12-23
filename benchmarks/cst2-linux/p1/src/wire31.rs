//! Only the transport is packed. Hashing always uses the exact canonical u32 frames.
use crate::{
    field::{E, P},
    merkle::{self, Hash},
    Tape,
};
use std::borrow::Cow;

pub(crate) const PACK: bool = !cfg!(feature = "raw32");
/// Packed frames are checked during expansion. Their little-endian byte
/// layout can be absorbed directly from the verifier's arithmetic storage.
pub(crate) const DIRECT: bool =
    PACK && cfg!(all(target_endian = "little", not(feature = "legacy-wire")));
pub(crate) const fn size(n: usize) -> usize {
    4 * n - if PACK { n / 8 } else { 0 }
}

// Eight little-endian 31-bit residues occupy 31 bytes. The last group of
// k<8 words uses 4*k bytes with exactly k zero high padding bits.
#[inline]
fn words(data: &[u8; 32]) -> [u32; 8] {
    std::array::from_fn(|i| u32::from_le_bytes(data[4 * i..4 * i + 4].try_into().unwrap()))
}
#[inline]
fn pack8(raw: &[u8; 32]) -> [u8; 32] {
    let x = words(raw);
    let mut dst = [0; 32];
    for i in 0..7 {
        let v = (x[i] >> i) | (x[i + 1] << (31 - i));
        dst[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
    }
    dst[28..].copy_from_slice(&(x[7] >> 7).to_le_bytes());
    dst
}
#[inline]
fn unpack8(src: &[u8; 32], raw: &mut [u8; 32]) -> u32 {
    let y = words(src);
    let mut largest = 0;
    for i in 0..8 {
        let prev = if i == 0 { 0 } else { y[i - 1] >> (32 - i) };
        let x = ((y[i] << i) | prev) & 0x7fff_ffff;
        raw[4 * i..4 * i + 4].copy_from_slice(&x.to_le_bytes());
        largest = largest.max(x);
    }
    largest
}

/// Pack the just-absorbed frame in place without touching the prefix.
pub(crate) fn finish(out: &mut Vec<u8>, start: usize) {
    if !PACK {
        return;
    }
    let raw = &mut out[start..];
    assert_eq!(raw.len() % 4, 0);
    let n = raw.len() / 4;
    let groups = n / 8;
    for i in 0..groups {
        let bytes = pack8(raw[32 * i..32 * i + 32].try_into().unwrap());
        raw[31 * i..31 * i + 31].copy_from_slice(&bytes[..31]);
    }
    let rem = 4 * (n % 8);
    if rem > 0 {
        let mut x = [0u8; 32];
        x[..rem].copy_from_slice(&raw[32 * groups..]);
        raw[31 * groups..31 * groups + rem].copy_from_slice(&pack8(&x)[..rem]);
    }
    out.truncate(start + size(n));
}

// All SIMD loads are bounded by the current frame. Each load may include
// the first byte of the next group, but that byte shifts out of lane 7.
// At an exact 31-byte boundary leave the final group to the scalar decoder.
// Otherwise the first byte of the partial group supplies the overlap.
#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
fn unpack_prefix(data: &[u8], raw: &mut [u8]) -> (usize, u32) {
    use std::arch::x86_64::*;
    let groups = if DIRECT {
        data.len().saturating_sub(1) / 31
    } else {
        (raw.len() / 32).saturating_sub(1)
    };
    if groups == 0 {
        return (0, 0);
    }
    assert!(data.len() > groups * 31 && raw.len() >= groups * 32);
    // SAFETY: the target enables AVX2. At i<groups the source ends no
    // later than 31*groups+1, and the destination no later than 32*groups.
    // Both pointers admit unaligned accesses. The two slices cannot alias.
    unsafe {
        let idx = _mm256_setr_epi32(7, 0, 1, 2, 3, 4, 5, 6);
        let left = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
        let right = _mm256_setr_epi32(32, 31, 30, 29, 28, 27, 26, 25);
        let mask = _mm256_set1_epi32(i32::MAX);
        let mut max = _mm256_setzero_si256();
        for i in 0..groups {
            let v = _mm256_loadu_si256(data.as_ptr().add(31 * i).cast());
            let prev = _mm256_permutevar8x32_epi32(v, idx);
            let a = _mm256_sllv_epi32(v, left);
            let b = _mm256_srlv_epi32(prev, right);
            let w = _mm256_and_si256(_mm256_or_si256(a, b), mask);
            max = _mm256_max_epu32(max, w);
            _mm256_storeu_si256(raw.as_mut_ptr().add(32 * i).cast(), w);
        }
        let mut limbs = [0u32; 8];
        _mm256_storeu_si256(limbs.as_mut_ptr().cast(), max);
        (groups, *limbs.iter().max().unwrap())
    }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
#[inline]
fn unpack_prefix(_: &[u8], _: &mut [u8]) -> (usize, u32) {
    (0, 0)
}

fn unpack_into(data: &[u8], raw: &mut [u8]) -> Option<()> {
    let n = raw.len() / 4;
    if raw.len() % 4 != 0 || data.len() != raw.len() - n / 8 {
        return None;
    }
    let (done, mut largest) = unpack_prefix(data, raw);
    let mut pad = [0u8; 32];
    for (src, dst) in data[done * 31..]
        .chunks_exact(31)
        .zip(raw[done * 32..].chunks_exact_mut(32))
    {
        pad[..31].copy_from_slice(src);
        largest = largest.max(unpack8(&pad, dst.try_into().unwrap()));
    }
    let rem = n % 8;
    if rem != 0 {
        let tail = &data[31 * (n / 8)..];
        if tail.last()? >> (8 - rem) != 0 {
            return None;
        }
        pad.fill(0);
        pad[..tail.len()].copy_from_slice(tail);
        let mut tmp = [0; 32];
        largest = largest.max(unpack8(&pad, &mut tmp));
        raw[32 * (n / 8)..].copy_from_slice(&tmp[..4 * rem]);
    }
    (largest < P).then_some(())
}

fn unpack(data: &[u8], n: usize) -> Option<Vec<u8>> {
    let mut raw = vec![0; n.checked_mul(4)?];
    unpack_into(data, &mut raw)?;
    Some(raw)
}

fn distinct(indices: &[usize]) -> usize {
    let mut v = indices.to_vec();
    v.sort_unstable();
    v.dedup();
    v.len()
}

// Only distinct leaves precede the authentication digests. Both widths
// are multiples of eight field words, so concatenation adds no padding.
pub(crate) fn path(out: &mut Vec<u8>, ids: &[usize], width: usize, proof: Vec<u8>) {
    if !PACK {
        out.extend(proof);
        return;
    }
    let split = width * distinct(ids);
    let start = out.len();
    out.extend_from_slice(&proof[..split]);
    finish(out, start);
    out.extend_from_slice(&proof[split..]);
}

/// Keep the same sorted indices for frame sizing and authentication.
pub(crate) struct Leaves<'a, 'i> {
    pub(crate) bytes: Cow<'a, [u8]>,
    plan: Option<merkle::OpenIds<'i>>,
}

/// EXPORT is used only in an interoperability pass outside the timed verifier.
pub(crate) struct Reader<'a, const EXPORT: bool> {
    pub src: &'a [u8],
    pub expanded: Vec<u8>,
}
impl<'a, const EXPORT: bool> Reader<'a, EXPORT> {
    pub fn new(src: &'a [u8]) -> Self {
        Self {
            src,
            expanded: Vec::new(),
        }
    }
    fn record(&mut self, data: &[u8]) {
        if EXPORT {
            self.expanded.extend_from_slice(data);
        }
    }
    pub fn plain(&mut self, n: usize) -> Option<&'a [u8]> {
        let (data, rest) = self.src.split_at_checked(n)?;
        self.src = rest;
        self.record(data);
        Some(data)
    }
    pub fn fields(&mut self, n: usize) -> Option<Cow<'a, [u8]>> {
        if !PACK {
            return self.plain(4 * n).map(Cow::Borrowed);
        }
        let (data, rest) = self.src.split_at_checked(size(n))?;
        let raw = unpack(data, n)?;
        self.src = rest;
        self.record(&raw);
        Some(Cow::Owned(raw))
    }
    /// Decode directly into the owned coefficient buffer, then absorb the
    /// same canonical bytes as the original parser. On a decoding error
    /// neither the input cursor nor the transcript has been advanced.
    #[inline]
    pub fn coefficients(&mut self, t: &mut Tape, tag: u8, out: &mut [u32]) -> Option<()> {
        if !DIRECT {
            return None;
        }
        let (data, rest) = self.src.split_at_checked(size(out.len()))?;
        // SAFETY: out is an exclusive slice of initialized, padding-free
        // u32 values. Every bit pattern is valid and ownership stays put.
        let raw = unsafe {
            std::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), std::mem::size_of_val(out))
        };
        unpack_into(data, raw)?;
        self.src = rest;
        self.record(raw);
        t.absorb(tag, raw);
        Some(())
    }
    #[inline]
    pub fn extensions(&mut self, t: &mut Tape, tag: u8, out: &mut [E]) -> Option<()> {
        const _: () = assert!(
            std::mem::size_of::<E>() == 24
                && std::mem::align_of::<E>() == std::mem::align_of::<u32>()
        );
        // SAFETY: E and F are repr(C), containing exactly six consecutive
        // u32s with no padding. No field operation is performed before the
        // canonical range check succeeds. An invalid frame is discarded.
        let limbs = unsafe {
            std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u32>(), out.len() * 6)
        };
        self.coefficients(t, tag, limbs)
    }
    pub fn leaves<'i>(&mut self, ids: &'i [usize], width: usize) -> Option<Leaves<'a, 'i>> {
        let (count, plan) = if cfg!(feature = "legacy-path") {
            (distinct(ids), None)
        } else {
            let plan = merkle::OpenIds::new(ids)?;
            (plan.len(), Some(plan))
        };
        let bytes = self.fields(count.checked_mul(width / 4)?)?;
        Some(Leaves { bytes, plan })
    }
    pub fn authenticate<'b>(
        &mut self,
        root: Hash,
        n: usize,
        width: usize,
        ids: &[usize],
        leaves: &'b Leaves<'a, '_>,
    ) -> Option<Vec<&'b [u8]>> {
        let before = self.src;
        let checked = if let Some(plan) = &leaves.plan {
            if plan.indices() != ids {
                return None;
            }
            plan.verify(root, n, width, &leaves.bytes, &mut self.src)?
        } else {
            merkle::verify_from_leaves(root, n, width, ids, &leaves.bytes, &mut self.src)?
        };
        if EXPORT {
            self.record(&before[..before.len() - self.src.len()]);
        }
        Some(checked)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn direct_frames_preserve_tape_cursor_and_order() {
        if !DIRECT {
            return;
        }
        for n in (0..32).chain([192, 768, 1184, 1295, 1383]) {
            let coeff: Vec<u32> = (0..n)
                .map(|i| ((i as u64 * 144781 + (P - 1) as u64) % P as u64) as u32)
                .collect();
            let raw: Vec<u8> = coeff.iter().flat_map(|x| x.to_le_bytes()).collect();
            let mut packed = raw.clone();
            finish(&mut packed, 0);
            packed.extend_from_slice(&[0xab, 0xcd]);
            let mut expected = Tape::new(b"wire regression");
            expected.absorb(11, &raw);
            let challenge = expected.challenge32();
            let mut reader = Reader::<true>::new(&packed);
            let mut tape = Tape::new(b"wire regression");
            let mut out = vec![u32::MAX; n];
            reader.coefficients(&mut tape, 11, &mut out).unwrap();
            assert_eq!(out, coeff);
            assert_eq!(reader.src, [0xab, 0xcd]);
            assert_eq!(reader.expanded, raw);
            assert_eq!(tape.challenge32(), challenge);
            if n % 6 == 0 {
                let mut reader = Reader::<false>::new(&packed);
                let mut tape = Tape::new(b"wire regression");
                let mut out = vec![E::ZERO; n / 6];
                reader.extensions(&mut tape, 11, &mut out).unwrap();
                let mut stream = &raw[..];
                for x in out {
                    assert_eq!(E::take(&mut stream), Some(x));
                }
                assert!(stream.is_empty());
                assert!(reader.expanded.is_empty());
                assert_eq!(reader.src, [0xab, 0xcd]);
                assert_eq!(tape.challenge32(), challenge);
            }
        }
    }
    #[test]
    fn direct_rejects_before_absorption() {
        if !DIRECT {
            return;
        }
        fn reject(frame: &[u8], n: usize) {
            let mut tape = Tape::new(b"invalid frame");
            let mut reader = Reader::<true>::new(frame);
            assert!(reader
                .coefficients(&mut tape, 11, &mut vec![0; n])
                .is_none());
            assert_eq!(reader.src, frame);
            assert!(reader.expanded.is_empty());
            assert_eq!(
                tape.challenge32(),
                Tape::new(b"invalid frame").challenge32()
            );
        }
        for n in [8, 12, 16, 23, 768, 1184, 1295, 1383] {
            reject(&vec![0; size(n) - 1], n);
            for i in [0, 7, n / 2, n - 1] {
                let mut frame = vec![0; n * 4];
                frame[4 * i..4 * i + 4].copy_from_slice(&P.to_le_bytes());
                finish(&mut frame, 0);
                reject(&frame, n);
            }
            if n % 8 != 0 {
                let mut frame = vec![0; size(n)];
                *frame.last_mut().unwrap() = 0x80;
                reject(&frame, n);
            }
        }
    }
    #[test]
    fn leaf_plan_is_bound_to_original_query_order() {
        if cfg!(feature = "legacy-path") {
            return;
        }
        let tree = merkle::Tree::new(vec![0; 256 * 8], 256);
        let ids = [4, 1, 4, 0, 2, 1];
        let mut proof = Vec::new();
        path(&mut proof, &ids, 256, tree.open(&ids));
        let mut reader = Reader::<true>::new(&proof);
        let leaves = reader.leaves(&ids, 256).unwrap();
        let tail = reader.src;
        let wrong = [1, 4, 4, 0, 2, 1];
        assert!(reader
            .authenticate(tree.root(), 8, 256, &wrong, &leaves)
            .is_none());
        assert_eq!(reader.src, tail);
        let checked = reader
            .authenticate(tree.root(), 8, 256, &ids, &leaves)
            .unwrap();
        assert_eq!(checked.len(), ids.len());
        assert!(reader.src.is_empty());
        assert_eq!(reader.expanded, tree.open(&ids));
    }
    #[test]
    fn packed_frames_match_bit_by_bit() {
        if !PACK {
            return;
        }
        for n in (0..80).chain([192, 768, 1184, 1295, 1383, 4608, 5376, 3552]) {
            let words: Vec<_> = (0..n)
                .map(|i| match i % 5 {
                    0 => P - 1,
                    1 => 0,
                    2 => 1,
                    3 => P / 2,
                    _ => ((i as u64 * 145313491 + 79) % P as u64) as u32,
                })
                .collect();
            let raw: Vec<_> = words.iter().flat_map(|x| x.to_le_bytes()).collect();
            let mut gold = vec![0u8; size(n)];
            for (i, &x) in words.iter().enumerate() {
                for b in 0..31 {
                    let bit = 31 * i + b;
                    gold[bit / 8] |= (((x >> b) & 1) as u8) << (bit % 8);
                }
            }
            let mut buf = vec![0x57; 7];
            buf.extend(&raw);
            finish(&mut buf, 7);
            assert_eq!(&buf[..7], &[0x57; 7]);
            assert_eq!(buf[7..], gold);
            assert_eq!(unpack(&gold, n).unwrap(), raw);
            if n % 8 != 0 {
                for b in 8 - n % 8..8 {
                    let mut extra = gold.clone();
                    *extra.last_mut().unwrap() |= 1 << b;
                    assert!(unpack(&extra, n).is_none());
                }
            }
        }
    }
    #[test]
    fn reject_large_field_words() {
        if !PACK {
            return;
        }
        for i in 0..23 {
            let mut bytes = vec![0; 23 * 4];
            bytes[4 * i..4 * i + 4].copy_from_slice(&P.to_le_bytes());
            finish(&mut bytes, 0);
            assert!(unpack(&bytes, 23).is_none());
        }
    }
}
