//! A 64-byte SHA-256 gate with no implicit data in the hash. The full
//! pre-gate transcript, challenge, nonce and digest determine the next XOF key.
use crate::engine::Tape;
use sha2::{Digest, Sha256};
use std::time::Instant;

pub struct Receipt {
    pub challenge: [u8; 32],
    pub threshold: u64,
    pub nonce: u64,
    pub ns: u128,
    pub offset: usize,
}
fn meets(d: &[u8; 32], h: u64) -> bool {
    u64::from_le_bytes(d[..8].try_into().unwrap()) < h
}
fn absorb(t: &mut Tape, ch: &[u8; 32], nonce: u64, d: &[u8; 32]) {
    let mut w = [0u8; 72];
    w[..32].copy_from_slice(ch);
    w[32..40].copy_from_slice(&nonce.to_le_bytes());
    w[40..].copy_from_slice(d);
    t.absorb(9, &w);
}
fn input(ch: &[u8; 32]) -> [u8; 64] {
    let mut a = [0; 64];
    a[..32].copy_from_slice(ch);
    a
}
pub fn write(t: &mut Tape, h: u64, buf: &mut Vec<u8>, stats: &mut Vec<Receipt>) {
    if h == 0 {
        return;
    }
    let c = t.challenge32();
    let start = Instant::now();
    let mut a = input(&c);
    // Each worker checks a disjoint residue class. Always use the lowest valid
    // nonce so thread count alone can never change the proof or the next key.
    let workers = crate::engine::workers::count();
    let first = if workers == 1 {
        0
    } else {
        use std::sync::atomic::{AtomicU64, Ordering};
        let best = AtomicU64::new(u64::MAX);
        let job = |i: usize| {
            let mut b = a;
            let mut n = i as u64;
            while n < best.load(Ordering::Relaxed) {
                b[32..40].copy_from_slice(&n.to_le_bytes());
                if meets(&Sha256::digest(b).into(), h) {
                    best.fetch_min(n, Ordering::Relaxed);
                    break;
                }
                if let Some(next) = n.checked_add(workers as u64) {
                    n = next
                } else {
                    break;
                }
            }
        };
        std::thread::scope(|sc| {
            for i in 1..workers {
                let j = &job;
                sc.spawn(move || j(i));
            }
            job(0);
        });
        best.into_inner()
    };
    for n in first..=u64::MAX {
        a[32..40].copy_from_slice(&n.to_le_bytes());
        let d = Sha256::digest(a).into();
        if meets(&d, h) {
            let ns = start.elapsed().as_nanos();
            stats.push(Receipt {
                challenge: c,
                nonce: n,
                ns,
                threshold: h,
                offset: buf.len(),
            });
            buf.extend(n.to_le_bytes());
            absorb(t, &c, n, &d);
            return;
        }
    }
    panic!("PoW space exhausted: abort proof")
}
pub fn read(t: &mut Tape, h: u64, buf: &mut &[u8]) -> Option<()> {
    if h == 0 {
        return Some(());
    }
    let (first, rest) = buf.split_at_checked(8)?;
    let c = t.challenge32();
    let mut a = input(&c);
    a[32..40].copy_from_slice(first);
    let d = Sha256::digest(a).into();
    if !meets(&d, h) {
        return None;
    }
    absorb(t, &c, u64::from_le_bytes(first.try_into().ok()?), &d);
    *buf = rest;
    Some(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn threshold_and_wire() {
        let mut a = [0u8; 32];
        a[..8].copy_from_slice(&0x0102030405060708u64.to_le_bytes());
        assert!(!meets(&a, 0x0102030405060708));
        assert!(meets(&a, 0x0102030405060709));
        let origin = || Tape::new(b"column-v2/open");
        let mut b = Vec::new();
        let mut s = Vec::new();
        let mut first = origin();
        write(&mut first, 1 << 56, &mut b, &mut s);
        let mut second = origin();
        let mut view = b.as_slice();
        assert!(read(&mut second, 1 << 56, &mut view).is_some());
        assert!(view.is_empty());
        assert_eq!(first.challenge32(), second.challenge32());
        let ch = origin().challenge32();
        let mut a = input(&ch);
        for n in 0..s[0].nonce {
            a[32..40].copy_from_slice(&n.to_le_bytes());
            assert!(!meets(&Sha256::digest(a).into(), 1 << 56))
        }
    }
}
