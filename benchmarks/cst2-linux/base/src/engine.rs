//! Fiat-Shamir and public setup streams. All frames are length prefixed.
use crate::field::{E, F, P};
use sha3::{Digest, Sha3_256};
use spongefish::{DefaultHash, DuplexSpongeInit, DuplexSpongeInterface};
#[derive(Clone)]
pub struct Tape(DefaultHash);
impl Tape {
    pub fn new(label: &[u8]) -> Self {
        Self(DefaultHash::init(&Sha3_256::digest(label).into()))
    }
    pub fn absorb(&mut self, tag: u8, data: &[u8]) {
        self.0
            .absorb(&[tag])
            .absorb(&(data.len() as u64).to_le_bytes())
            .absorb(data);
    }
    pub fn challenge32(&mut self) -> [u8; 32] {
        self.0.squeeze_array()
    }
    pub(crate) fn limb(&mut self) -> u32 {
        loop {
            let x = u32::from_le_bytes(self.0.squeeze_array()) & 0x7fffffff;
            if x < P {
                return x;
            }
        }
    }
    pub fn base(&mut self) -> F {
        F(self.limb(), self.limb())
    }
    pub fn ext(&mut self) -> E {
        E(self.base(), self.base(), self.base())
    }
    pub fn vector(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.ext()).collect()
    }
    pub fn index(&mut self, n: usize) -> usize {
        assert!(n.is_power_of_two() && n <= u32::MAX as usize);
        (u32::from_le_bytes(self.0.squeeze_array()) as usize) & (n - 1)
    }
}
pub(crate) mod workers {
    use rayon::prelude::*;
    pub fn count() -> usize {
        rayon::current_num_threads()
    }
    pub fn hashes(n: usize, f: impl Fn(usize) -> [u8; 32] + Sync) -> Vec<[u8; 32]> {
        if n < 1024 {
            (0..n).map(f).collect()
        } else {
            (0..n).into_par_iter().with_min_len(512).map(&f).collect()
        }
    }
}
